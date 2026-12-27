import Melting.Upper.Factor
import Melting.Upper.Blocks
import Melting.Neutral

/-! Finite face and edge sets of the actual reference measure. -/
noncomputable section
open Orientation Real Finset
namespace Melting.Upper

def sign (f : Face) (e : Edge) : ℝ :=
  (if f = leftFace e then 1 else 0) - (if f = rightFace e then 1 else 0)

def coeff (Λ : Region) (f : ↥(faces Λ)) (e : ↥(edges Λ)) := sign f e

private lemma one_entry {ι : Type} [DecidableEq ι] (s : Finset ι) (i : ι) :
    ∑ j ∈ s, |(if j = i then 1 else 0 : ℝ)| ≤ 1 := by
  simp only [apply_ite abs,abs_one,abs_zero,sum_ite_eq']
  split <;> norm_num

lemma coeff_col (Λ : Region) (e : ↥(edges Λ)) : ∑ i, |coeff Λ i e| ≤ 2 := by
  unfold coeff
  rw [← sum_subtype (faces Λ) (fun _ => Iff.rfl) (fun f => |sign f e|)]
  unfold sign
  apply (sum_le_sum fun _ _ => abs_sub _ _).trans
  rw [sum_add_distrib]
  linarith only [one_entry (faces Λ) (leftFace e),one_entry (faces Λ) (rightFace e)]

lemma coeff_row (Λ : Region) (f : ↥(faces Λ)) : ∑ e, |coeff Λ f e| ≤ 3 := by
  unfold coeff
  rw [← sum_subtype (edges Λ) (fun _ => Iff.rfl) (fun e => |sign f e|)]
  have h (e : Edge) : sign f e = curl (Pi.single e (1:ℝ)) f := (Hot.curl_one _ _ _).symm
  have he (i : Edge) : ∑ e ∈ edges Λ, |(Pi.single e (1:ℝ)) i| ≤ 1 := by
    simpa only [Pi.single_apply,eq_comm] using one_entry (edges Λ) i
  simp_rw [h]
  obtain ⟨⟨x,u⟩,_⟩ := f
  cases u <;> simp only [curl,Bool.false_eq_true,↓reduceIte]
  · apply (sum_le_sum fun _ _ => abs_sub _ _).trans
    rw [sum_add_distrib]
    apply (add_le_add (sum_le_sum fun _ _ => abs_sub _ _) (he (x,2))).trans
    rw [sum_add_distrib]
    linarith only [he (x+a,1),he (x+b,0)]
  · apply (sum_le_sum fun _ _ => abs_sub _ _).trans
    rw [sum_add_distrib]
    apply (add_le_add (sum_le_sum fun _ _ => abs_add_le _ _) (he (x,1))).trans
    rw [sum_add_distrib]
    linarith only [he (x,0),he (x,2)]

lemma coarse_small (Λ : Region) (K : ℝ) {t : ℝ} (ht : 0 < t) {n : ℕ}
    (hn : 0 < n) (h₁ : 2/(n:ℝ) ≤ width K) (h₂ : 48*t*tiltCost K ≤ n) :
    SmallMap (faceMatrix t (coeff Λ)) K n :=
  faceMatrix_small K ht _ (coeff_row _) (coeff_col _) hn h₁ h₂

lemma incidence_curl (Λ : Region) (X : Edge → CV) (hx : ∀ e, e ∉ edges Λ → X e = 0) :
    incidence (coeff Λ) (fun e : ↥(edges Λ) => X e) = fun f : ↥(faces Λ) => curl X f := by
  have he : (∑ e ∈ edges Λ, Pi.single e (X e)) = X := by
    funext j
    rw [Finset.sum_apply]
    simp only [Pi.single_apply,sum_ite_eq]
    split <;> simp_all
  funext f
  change ∑ e : ↥(edges Λ), (sign f e:ℂ) • X e = circulation X f
  rw [← sum_subtype (edges Λ) (fun _ => Iff.rfl) (fun e => (sign f e:ℂ) • X e)]
  conv_rhs => rw [← he,map_sum,Finset.sum_apply]
  apply sum_congr rfl
  intro e _
  change _ = curl _ _
  rw [Hot.curl_one,sign]
  split_ifs <;> simp

def edgeValue (s : State) (e : Edge) := s.1 (head e) - s.1 (tail e) - vec (s.2 e)

lemma cart_edge (s : State) (e : Edge) : cart (edgeValue s e) = B s e := by
  ext <;> simp [B,u,d,cart,lat,edgeValue,vec] <;> ring

lemma curl_value (s : State) (f : Face) :
    curl (fun e => liftR (edgeValue s e)) f = liftR (vec (-q s f)) := by
  obtain ⟨x,u⟩ := f
  cases u <;> apply Prod.ext <;>
    simp [curl,edgeValue,q,vec,liftR,head,tail,add_right_comm x a b] <;> ring

def sampleField (Λ : Region) (s : Sample Λ) (e : ↥(edges Λ)) :=
  liftR (edgeValue (fill Λ 0 s) e)
def sampleCurl (Λ : Region) (s : Sample Λ) (f : ↥(faces Λ)) := -q (fill Λ 0 s) f

lemma sample_incidence (Λ : Region) (s : Sample Λ) :
    incidence (coeff Λ) (sampleField Λ s) = liftArray (vec ∘ sampleCurl Λ s) := by
  have hx (e : Edge) (he : e ∉ edges Λ) : liftR (edgeValue (fill Λ 0 s) e) = 0 := by
    have hh := he
    rw [edge_mem_iff,not_or] at hh
    simp [edgeValue,fill,he,hh,vec,liftR]
  unfold sampleField
  rw [incidence_curl Λ _ hx]
  exact funext fun f => curl_value _ _

lemma W_neg (κ : ℝ) (n : ℕ) (i : T) : W κ n (-i) = W κ n i := by
  have h (j : T) : law κ 0 (-j) = law κ 0 j := by
    simp [law,weight,logWeight,lat_sq,dot]
  unfold W
  induction n generalizing i with
  | zero => simp [conv]
  | succ n ih =>
    rw [conv,conv,← (Equiv.neg T).tsum_eq (fun j => law κ 0 j * conv (law κ 0) n (-i-j))]
    exact tsum_congr fun j => by
      change law κ 0 (-j) * conv (law κ 0) n (-i - -j) = _
      rw [h,show -i - -j = -(i-j) by abel,ih]

end Melting.Upper

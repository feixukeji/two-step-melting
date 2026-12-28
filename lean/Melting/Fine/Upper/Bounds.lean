import Melting.Fine.Upper.Rotation

noncomputable section
open Orientation Real Finset
open Melting.Upper.Block
namespace Melting.Fine.Upper
variable {Λ : Region} {H : T → ℝ} {w M : ℝ}

def toll (H : T → ℝ) (e : Edge) :=
  4*π * (2*|grad H e|+‖adj (stress H e)‖)
def rotation (x : T) := Strain.coords (J (lat x))

lemma norm_sq (v : V) : ‖v‖^2 ≤ Orientation.sq v := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  simp only [Orientation.sq,dot]
  rcases le_total |v.1| |v.2| with h|h
  · rw [max_eq_right h,sq_abs]; nlinarith [sq_nonneg v.1]
  · rw [max_eq_left h,sq_abs]; nlinarith [sq_nonneg v.2]

lemma adj_bound (v : V) : ‖adj v‖^2 ≤ 2*Orientation.sq v := by
  apply (norm_sq _).trans
  simp only [Orientation.sq,dot,adj,area]
  have hh := congrArg (fun t => t*v.2^2) (sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
  linarith only [hh,sq_nonneg (v.1/2-√3/2*v.2),sq_nonneg v.1,sq_nonneg v.2]

lemma stress_bound (h : ∀ x ∉ Λ, H x = 0) :
    (∑ e ∈ edges Λ, Orientation.sq (stress H e)) ≤ 2 * dirichlet Λ H := by
  let X : BondArray Λ := fun e => stress H e
  have hx (e) (he : e ∉ edges Λ) : extendB Λ X e = 0 := by simp [extendB_apply,he]
  have he (e) (he : e ∈ edges Λ) : extendB Λ X e = stress H e := by
    rw [extendB_apply,dite_eq_left he]
  have hs : Function.HasFiniteSupport (extendB Λ X) := (edges Λ).finite_toSet.subset
    fun e he => by_contra fun hn => he (hx e hn)
  have heq := Orientation.adjoint (curl (rot H)) hs
  rw [finsum_eq_sum_of_support_subset _ (s := faces Λ)
      (fun f hf => by_contra fun hn => hf (by simp [inactive_curl _ hx f hn,dot])),
    finsum_eq_sum_of_support_subset _ (s := edges Λ)
      (fun e he => by_contra fun hn => he (by simp [hx _ hn,dot]))] at heq
  rw [sum_congr rfl (g := fun e => Orientation.sq (stress H e)) (fun e hm => by
    rw [he e hm]; rfl)] at heq
  have hc := Hot.curl_boundV hx
  rw [sum_congr rfl (g := fun e => Orientation.sq (stress H e)) (fun e hm => by rw [he e hm])] at hc
  have hb (v u : V) : 12*dot v u ≤ 36*Orientation.sq v + Orientation.sq u := by
    simp only [dot,Orientation.sq]
    linarith only [sq_nonneg (6*v.1-u.1),sq_nonneg (6*v.2-u.2)]
  have hi := sum_le_sum (s := faces Λ) (fun f _ => hb (curl (rot H) f) (curl (extendB Λ X) f))
  rw [sum_add_distrib,← mul_sum,← mul_sum,heq] at hi
  have hn : 0 ≤ dirichlet Λ H := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hi,hc,rot_energy h,hn]

lemma stress_sup (hm : 0 ≤ M) (hg : ∀ e, |grad H e| ≤ M) (e) :
    ‖adj (stress H e)‖ ≤ 4*M := by
  have hc (f) : Orientation.sq (curl (rot H) f) ≤ M^2 := by
    have ht (i) : grad H i ^2 ≤ M^2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hg i) 2
    have hh := rot_face H f
    obtain ⟨x,k⟩ := f
    cases k <;> simp only [incidence,Pi.neg_apply,Bool.false_eq_true,↓reduceIte] at hh
    · linarith only [hh,ht (x+a,1),ht (x+b,0),ht (x,2),sq_nonneg M]
    · linarith only [hh,ht (x,0),ht (x,2),ht (x,1),sq_nonneg M]
  have he : stress H e = curl (rot H) (leftFace e) - curl (rot H) (rightFace e) := by
    obtain ⟨x,i⟩ := e
    fin_cases i <;> simp [stress,dual,leftFace,rightFace]
  have hs (v u : V) : Orientation.sq (v-u) ≤ 2*(Orientation.sq v+Orientation.sq u) := by
    simp only [Orientation.sq,dot,Prod.fst_sub,Prod.snd_sub]
    linarith only [sq_nonneg (v.1+u.1),sq_nonneg (v.2+u.2)]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply (adj_bound _).trans
  rw [he]
  linarith only [hs (curl (rot H) (leftFace e)) (curl (rot H) (rightFace e)),
    hc (leftFace e),hc (rightFace e),sq_nonneg M]

lemma toll_sup (hm : 0 ≤ M) (hg : ∀ e, |grad H e| ≤ M) (e) :
    toll H e ≤ 24*π*M := by
  unfold toll
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hg e) (by norm_num : (0:ℝ) ≤ 2)) (stress_sup hm hg e))
    (by positivity))
  exact le_of_eq (by ring)

lemma toll_sum (h : ∀ x ∉ Λ, H x = 0) :
    ∑ e ∈ edges Λ, toll H e ^2 ≤ 256*π^2 * dirichlet Λ H := by
  have he (e) : toll H e^2 ≤ 128*π^2*grad H e^2 + 64*π^2*Orientation.sq (stress H e) := by
    have ht := adj_bound (stress H e)
    rw [toll,mul_pow]
    apply le_trans (b := (4*π)^2*(8*grad H e^2+4*Orientation.sq (stress H e)))
    · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      linarith only [ht,sq_abs (grad H e),sq_nonneg (2*|grad H e|-‖adj (stress H e)‖)]
    exact le_of_eq (by ring)
  apply (sum_le_sum (fun e _ => he e)).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have ht := stress_bound h
  unfold dirichlet at *
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg π)]

lemma rot_diff (e : Edge) : d rotation e = Melting.Upper.Twist.tangent e := by
  rw [d,rotation,rotation,← map_sub]
  change Strain.coords _ = Strain.coords (J (dir e))
  congr 1; simp [dir,J]; ring

lemma turn_norm (hw : 0 < w) (H : T → ℝ) (e : Edge) :
    ‖turn w H e - H (tail e) • d rotation e‖ ≤ |grad H e|+‖adj (stress H e)‖ := by
  have hs : 0 ≤ speed w := by unfold speed; positivity
  have hs' : speed w ≤ 1 := by unfold speed; rw [div_le_iff₀ (by positivity)]; linarith
  rw [turn,rot,map_smul,rot_diff,sub_right_comm]
  change ‖_ • Melting.Upper.Twist.tangent e - _ • Melting.Upper.Twist.tangent e - _‖ ≤ _
  rw [← sub_smul]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs]
  apply add_le_add _ (mul_le_of_le_one_left (norm_nonneg _) hs')
  rw [show (H (head e)+H (tail e))/2-H (tail e) = grad H e/2 by unfold grad; ring,
    abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left (Melting.Upper.Twist.tangent_bound e)
    (by positivity : 0 ≤ |grad H e|/2)).trans_eq (by ring)

lemma local_turn (hw : 0 < w) (h : ∀ x ∉ Λ, H x = 0)
    {D : ℝ} (ht : ∀ e, D * toll H e ≤ 1) : Local Λ D (turn w H) (toll H) := by
  refine ⟨fun e => by unfold toll; positivity,fun e _ => ht e,H,rotation,h,fun e _ => ⟨?_,?_⟩⟩
  · unfold toll
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change _ + |grad H e| ≤ _
    linarith only [turn_norm hw H e]
  · rw [rot_diff]; exact Melting.Upper.Twist.tangent_bound _

end Melting.Fine.Upper

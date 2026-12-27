import Melting.Upper.Position
import Orientation.Strain

/-! The coarse precision in lattice coordinates. The unscaled operator
P*P+C*C is denoted by op. The physical inner product includes the Gram
matrix of the lattice. -/
noncomputable section
open Orientation Real Finset Function
namespace Melting.Upper
namespace Gaussian

variable {Λ : Region}

def inner (X Y : BondArray Λ) := ∑ e ∈ edges Λ, dot (embed X e) (embed Y e)
def cost (X : BondArray Λ) := quad Λ (embed X)
def op (X : BondArray Λ) : BondArray Λ := fun e =>
  latticeCoords (P (embed X) e • dir e + dual (curl (embed X)) e)

lemma embed_out (X : BondArray Λ) (e) (he : e ∉ edges Λ) : embed X e = 0 := by
  simp [embed,he]

lemma embed_fin (X : BondArray Λ) : HasFiniteSupport (embed X) :=
  (edges Λ).finite_toSet.subset fun e he => by_contra fun hn => he (embed_out X e hn)

lemma inner_nonneg (X : BondArray Λ) : 0 ≤ inner X X :=
  sum_nonneg fun _ _ => sq_nonneg' _

lemma symmetry (X Y : BondArray Λ) : inner X Y = inner Y X := by
  apply sum_congr rfl
  intro e _
  unfold dot; ring

lemma inner_sub (X Y Z : BondArray Λ) : inner (X-Y) Z = inner X Z - inner Y Z := by
  rw [inner,inner,inner,← sum_sub_distrib]
  apply sum_congr rfl
  intro e he
  simp [embed,he,cart,dot]; ring

lemma inner_smul (X Y : BondArray Λ) (t : ℝ) : inner (t • X) Y = t * inner X Y := by
  rw [inner,inner,mul_sum]
  apply sum_congr rfl
  intro e he
  simp [embed,he,cart,dot]; ring

lemma inner_sub_right (X Y Z : BondArray Λ) : inner Z (X-Y) = inner Z X - inner Z Y := by
  rw [symmetry,inner_sub,symmetry X,symmetry Y]

lemma inner_smul_right (X Y : BondArray Λ) (t : ℝ) : inner X (t • Y) = t*inner X Y := by
  rw [symmetry,inner_smul,symmetry Y]

lemma product (X Y : BondArray Λ) :
    inner (op X) Y = (∑ e ∈ edges Λ, P (embed X) e * P (embed Y) e) +
      ∑ f ∈ faces Λ, dot (curl (embed X) f) (curl (embed Y) f) := by
  have hh := Orientation.adjoint (curl (embed X)) (embed_fin Y)
  rw [finsum_eq_sum_of_support_subset _ (s := faces Λ),
    finsum_eq_sum_of_support_subset _ (s := edges Λ)] at hh
  · rw [hh,← sum_add_distrib]
    apply sum_congr rfl
    intro e he
    have heq : embed (op X) e = P (embed X) e • dir e + dual (curl (embed X)) e := by
      simp only [embed,op,he,↓reduceDIte,cart_latticeCoords]
    rw [heq]
    simp [P,dot]; ring
  · intro e he
    exact by_contra fun hn => he (by simp [embed_out Y e hn,dot])
  · intro f hf
    exact by_contra fun hn => hf (by simp [inactive_curl _ (embed_out Y) f hn,dot])

lemma adj (X Y : BondArray Λ) : inner X (op Y) = inner (op X) Y := by
  rw [symmetry,product,product]
  congr 1
  · exact sum_congr rfl fun _ _ => mul_comm _ _
  · apply sum_congr rfl
    intro f _
    unfold dot; ring

lemma op_self (X : BondArray Λ) : inner (op X) X = cost X := by
  rw [product]
  simp only [cost,quad,Orientation.sq,pow_two]

lemma cost_sub (X Y : BondArray Λ) :
    cost (X-Y) = cost X + cost Y - 2*inner (op X) Y := by
  rw [← op_self,inner_sub_right,← adj _ X,← adj _ Y,inner_sub,inner_sub,
    adj X,adj Y Y,symmetry Y (op X),op_self,op_self,adj X Y]
  ring

lemma tri (x y z : V) : Orientation.sq (x+y-z) ≤
    3*(Orientation.sq x+Orientation.sq y+Orientation.sq z) := by
  have h := sq_nonneg' (x-y)
  have h' := sq_nonneg' (x+z)
  have h'' := sq_nonneg' (y+z)
  simp only [Orientation.sq,dot,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at *
  linarith

lemma circ_cost (X : BondArray Λ) :
    ∑ f ∈ faces Λ, Orientation.sq (curl (embed X) f) ≤ 6 * inner X X := by
  let L := fun e => Orientation.sq (embed X e)
  let R := fun e => -L e
  have hs : HasFiniteSupport L := (edges Λ).finite_toSet.subset fun e he =>
    by_contra fun hn => he (by simp [L,embed_out X e hn])
  have ht : HasFiniteSupport R := hs.neg
  have hh := sum_incidence hs ht
  have hb (f : Face) : 0 ≤ Orientation.incidence L R f := by
    obtain ⟨x,k⟩ := f
    cases k <;> simp only [Orientation.incidence,R,sub_neg_eq_add,Bool.false_eq_true,↓reduceIte]
      <;> exact add_nonneg (add_nonneg (sq_nonneg' _) (sq_nonneg' _)) (sq_nonneg' _)
  rw [finsum_eq_sum_of_support_subset _ (s := edges Λ)
    (show support (fun e => L e - R e) ⊆ ↑(edges Λ) from fun e he =>
      by_contra fun hn => he (by simp [L,R,embed_out X e hn]))] at hh
  have he : (∑ e ∈ edges Λ, (L e - R e)) = 2*inner X X := by
    simp only [R,sub_neg_eq_add,sum_add_distrib,two_mul]; rfl
  rw [he] at hh
  have hle : ∑ f ∈ faces Λ, Orientation.incidence L R f ≤ 2*inner X X := by
    rw [← hh]
    let D := (finite_incidence hs ht).toFinset
    rw [finsum_eq_sum_of_support_subset _ (s := D ∪ faces Λ)
      (by intro f hf; exact mem_union_left _ (Set.Finite.mem_toFinset _ |>.mpr hf))]
    exact sum_le_sum_of_subset_of_nonneg subset_union_right fun _ _ _ => hb _
  apply le_trans _ (show 3*(∑ f ∈ faces Λ, Orientation.incidence L R f) ≤ 6*inner X X by linarith)
  rw [mul_sum]
  apply sum_le_sum
  rintro ⟨x,k⟩ _
  cases k
  · simpa [curl,Orientation.incidence,L,R,sub_eq_add_neg,Orientation.sq,dot] using
      tri (embed X (x+a,1)) (-embed X (x+b,0)) (embed X (x,2))
  · simpa [curl,Orientation.incidence,L,R] using
      tri (embed X (x,0)) (embed X (x,2)) (embed X (x,1))

theorem cost_le (X : BondArray Λ) : cost X ≤ 7*inner X X := by
  have hp : ∑ e ∈ edges Λ, P (embed X) e ^ 2 ≤ inner X X := by
    apply sum_le_sum
    intro e _
    exact (sq_dot_le _ _).trans_eq (by rw [dir_sq,one_mul]; rfl)
  unfold cost quad
  linarith only [hp,circ_cost X]

theorem op_bound (X : BondArray Λ) : inner (op X) (op X) ≤ 7*cost X := by
  have h : 0 ≤ cost (op X - (7:ℝ) • X) := quad_nonneg _ _
  rw [cost_sub,inner_smul_right] at h
  have h₁ : cost ((7:ℝ) • X) = 7^2 * cost X := quad_smul _ _ _
  have h₂ : inner (op (op X)) X = inner (op X) (op X) := (adj _ _).symm
  linarith only [h,h₁,h₂,cost_le (op X)]

end Gaussian
end Melting.Upper

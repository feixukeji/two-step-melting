import Melting.UniformLift

noncomputable section
open Orientation Finset Real
namespace Melting.Hot

lemma sq3_nonneg (u) : 0 ≤ sq3 u := by unfold sq3; positivity
lemma sq3_two (u v : Offset) : sq3 (u+v) ≤ 2*(sq3 u + sq3 v) := by
  simp only [sq3,Prod.fst_add,Prod.snd_add]
  linarith only [sq_nonneg (u.1.1-v.1.1),sq_nonneg (u.1.2-v.1.2),sq_nonneg (u.2-v.2)]
lemma sq3_mul (t : ℝ) (u : Offset) : sq3 (t • u) = t^2 * sq3 u := by
  simp [sq3]; ring
lemma sq3_sum {I : Type} (S : Finset I) (f : I → Offset) :
    sq3 (∑ i ∈ S, f i) ≤ S.card * ∑ i ∈ S, sq3 (f i) := by
  have hc (a : I → ℝ) : (∑ i ∈ S, a i)^2 ≤ S.card * ∑ i ∈ S, (a i)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) a
  simp only [sq3,Prod.fst_sum,Prod.snd_sum,sum_add_distrib,mul_add]
  exact add_le_add (add_le_add (hc _) (hc _)) (hc _)

variable {Λ : Region} {K : ℝ}
namespace Template

variable (L : Template Λ K)

def near (e : Edge) := Finset.univ.filter fun i => e ∈ starEdges (L.pivot i)

lemma near_card (e : Edge) : (L.near e).card ≤ 12 := by
  let F := starFaces (tail e) ∪ starFaces (head e)
  have hh : (L.near e).image Subtype.val ⊆ F := by
    intro f hf
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
    have hn := L.incident i
    rcases (star_end _ _).mp (mem_filter.mp hi).2 with h|h
    · rw [h] at hn; exact mem_union_left _ hn
    · rw [h] at hn; exact mem_union_right _ hn
  rw [← card_image_of_injective (L.near e) Subtype.val_injective]
  exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_stars _).2 (card_stars _).2))

def summand (y : RealCharges Λ) (e : Edge) (i : ↥(faces Λ)) :=
  (y i).1 • locField (L.U i) e + (y i).2 • locField (L.V' i) e

lemma lift_sum (y : RealCharges Λ) (e : ↥(edges Λ)) :
    L.liftReal y e = ∑ i ∈ L.near e, L.summand y e i := by
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  have h : (e : Edge) ∉ starEdges (L.pivot i) := by simpa [near] using hi
  have h₁ := (L.left i).1 _ h
  have h₂ := (L.right i).1 _ h
  simp [summand,locField,castLabel,h₁,h₂]

lemma lift_edge (y : RealCharges Λ) (e : ↥(edges Λ)) :
    sq3 (L.liftReal y e) ≤ 24*K * ∑ i ∈ L.near e, Orientation.sq (y i) := by
  rw [L.lift_sum]
  apply (sq3_sum _ _).trans
  have h : ((L.near e).card:ℝ) ≤ 12 := by exact_mod_cast L.near_card e
  apply le_trans (mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => sq3_nonneg _))
  rw [Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  unfold summand
  have ht := sq3_two ((y i).1 • locField (L.U i) e) ((y i).2 • locField (L.V' i) e)
  rw [sq3_mul,sq3_mul] at ht
  unfold Orientation.sq dot
  linarith only [ht,mul_le_mul_of_nonneg_left ((L.left i).2.2 e) (sq_nonneg (y i).1),
    mul_le_mul_of_nonneg_left ((L.right i).2.2 e) (sq_nonneg (y i).2)]

lemma lift_norm (hk : 0 < K) (y : RealCharges Λ) :
    total3 (L.liftReal y) ≤ 144*K * ∑ i, Orientation.sq (y i) := by
  apply (sum_le_sum (s := univ) (fun i _ => L.lift_edge y i)).trans
  rw [← Finset.mul_sum, show (144:ℝ)*K = (24*K)*6 by ring, mul_assoc (24*K) 6]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [near,sum_filter]
  rw [sum_comm,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg' _)
  let D := Finset.univ.filter (fun e : ↥(edges Λ) => (e : Edge) ∈ starEdges (L.pivot i))
  have h : D.image Subtype.val ⊆ starEdges (L.pivot i) := by
    intro e he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hj).2
  have hh := card_le_card h
  rw [card_image_of_injective _ Subtype.val_injective,star_size] at hh
  exact_mod_cast hh

end Template
end Melting.Hot

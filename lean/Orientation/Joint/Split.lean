import Orientation.Gram
import Orientation.Joint.Sites

/-! Gaussian splitting directly on sampled extensions. Each disjoint stress
removes exactly 1/C₂ times the square of its normalized pairing. The unused
part of its norm is represented by one extra real coordinate. -/
noncomputable section
open Function Real
namespace Orientation.Joint

variable {α : Type} [Fintype α] {C : ℝ} {m : α → ℕ} {ρ : α → Face → V}
  {Λ : Region}

private lemma residual_square {κ : Type} [Fintype κ] (D : Finset Edge)
    (p : Edge → ℝ) (v : κ → Edge → ℝ) (c : κ → ℝ) (d : ℝ)
    (ho : ∀ e i j, i ≠ j → v i e * v j e = 0)
    (hv : ∀ i, ∑ e ∈ D, v i e ^ 2 ≤ d)
    (he : ∀ i, ∑ e ∈ D, v i e * p e = d * c i) :
    (∑ e ∈ D, (p e - ∑ i, c i * v i e)^2) +
       ∑ i, (c i * √(d - ∑ e ∈ D, v i e ^ 2))^2 =
    (∑ e ∈ D, p e ^ 2) - d * ∑ i, c i ^ 2 := by
  classical
  have hsq (e : Edge) : (∑ i, c i * v i e)^2 = ∑ i, c i ^2 * v i e ^2 := by
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Fintype.sum_eq_single i]
    · ring
    · intro j hj
      rw [mul_mul_mul_comm,ho e i j hj.symm,mul_zero]
  have hid (e : Edge) : (p e - ∑ i, c i * v i e)^2 =
      p e^2 - ∑ i, (2*c i * (v i e * p e) - c i^2 * v i e^2) := by
    rw [sub_sq,hsq,Finset.sum_sub_distrib,Finset.mul_sum]
    rw [show (∑ i, 2*p e*(c i*v i e)) = ∑ i, 2*c i*(v i e*p e) from
      Finset.sum_congr rfl (by intros; ring)]
    ring
  simp_rw [hid]
  rw [Finset.sum_sub_distrib,Finset.sum_comm,sub_add,Finset.mul_sum]
  congr 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,he,mul_pow,
    sq_sqrt (sub_nonneg.mpr (hv i))]
  ring

def amplitudeAt (A : AiryTests (faces Λ) ρ m C) (t : TestIndex m) :=
  ∑ f ∈ faces Λ, dot (airyField (A.χ t) f) (ρ t.1 f)

def coefficient (A : AiryTests (faces Λ) ρ m C) (p : Sample Λ) (t : TestIndex m) :=
  faceTest (faces Λ) (airyField (A.χ t)) (fill Λ 0 p) / amplitudeAt A t

def vector (A : AiryTests (faces Λ) ρ m C) (t : TestIndex m) (e : Edge) :=
  -airyStress (A.χ t) e / (C * amplitudeAt A t)

omit [Fintype α] in
lemma amplitude_pos (A : AiryTests (faces Λ) ρ m C) (t : TestIndex m) :
    0 < amplitudeAt A t := lt_of_lt_of_le zero_lt_one (A.own t)

omit [Fintype α] in
lemma vector_orthogonal (A : AiryTests (faces Λ) ρ m C) (e : Edge) (i j : TestIndex m)
    (hij : i ≠ j) : vector A i e * vector A j e = 0 := by
  by_cases h : e ∈ A.D i
  · have hj : e ∉ A.D j := Finset.disjoint_left.mp (A.disj (Set.mem_univ _) (Set.mem_univ _) hij) h
    simp [vector,A.supp j e hj]
  · simp [vector,A.supp i e h]

omit [Fintype α] in
lemma vector_size (A : AiryTests (faces Λ) ρ m C) (hC : 0 < C) (t : TestIndex m) :
    ∑ e ∈ edges Λ, vector A t e ^ 2 ≤ C⁻¹ := by
  have ha : 1 ≤ amplitudeAt A t := A.own t
  have hp := amplitude_pos A t
  have hu : ∑ e ∈ edges Λ, airyStress (A.χ t) e ^ 2 ≤ C := by
    apply le_trans _ (A.bound t)
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_union_left (s₁ := edges Λ) (s₂ := A.D t)) (fun _ _ _ => sq_nonneg _))
    apply le_of_eq
    exact (Finset.sum_subset Finset.subset_union_right
      (fun e _ he => by simp [A.supp t e he])).symm
  simp only [vector,div_pow,neg_sq,← Finset.sum_div]
  rw [div_le_iff₀ (by positivity)]
  apply hu.trans
  field_simp
  nlinarith

omit [Fintype α] in
lemma vector_pair (A : AiryTests (faces Λ) ρ m C) (p : Sample Λ) (t : TestIndex m) :
    ∑ e ∈ edges Λ, vector A t e * elong p e = C⁻¹ * coefficient A p t := by
  have hh (e : Edge) : dot (dual (airyField (A.χ t)) e) (B (fill Λ 0 p) e) =
      airyStress (A.χ t) e * elong p e := by
    rw [airy_identity]
    simp [dot,elong,P]
    ring
  simp only [coefficient,charge_adjoint,hh,vector,div_mul_eq_mul_div,neg_mul,← Finset.sum_div,
    Finset.sum_neg_distrib]
  simp only [div_eq_mul_inv,mul_inv]
  ring

def remainder (A : AiryTests (faces Λ) ρ m C) (p : Sample Λ) (e : Edge) :=
  elong p e - ∑ i, coefficient A p i * vector A i e

def extra (A : AiryTests (faces Λ) ρ m C) (p : Sample Λ) (i : TestIndex m) :=
  coefficient A p i * √(C⁻¹ - ∑ e ∈ edges Λ, vector A i e ^ 2)

theorem split_square (A : AiryTests (faces Λ) ρ m C) (hC : 0 < C) (p q : Sample Λ) :
    (∑ e ∈ edges Λ, (remainder A p e - remainder A q e)^2) +
       ∑ i, (extra A p i - extra A q i)^2 =
    (∑ e ∈ edges Λ, elong (p-q) e ^ 2) -
       C⁻¹ * ∑ i, (coefficient A p i - coefficient A q i)^2 := by
  have he (i : TestIndex m) : ∑ e ∈ edges Λ, vector A i e * elong (p-q) e =
      C⁻¹ * (coefficient A p i - coefficient A q i) := by
    simp only [elong_sub,mul_sub,Finset.sum_sub_distrib,vector_pair]
  have hh := residual_square (edges Λ) (elong (p-q)) (vector A)
    (fun i => coefficient A p i - coefficient A q i) C⁻¹ (vector_orthogonal A) (vector_size A hC) he
  simp only [elong_sub,sub_mul,Finset.sum_sub_distrib] at hh
  rw [← show (∑ e ∈ edges Λ, (elong p e - elong q e)^2) =
      ∑ e ∈ edges Λ, elong (p-q) e ^2 by simp [elong_sub],← hh]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  unfold remainder
  ring

theorem split_coefficients (A : AiryTests (faces Λ) ρ m C) (p q : Sample Λ)
    (c : α → ℝ) (hc : ∀ f ∈ faces Λ, lat (charge p f - charge q f) = combine ρ c f) :
    ∑ i, (coefficient A p i - coefficient A q i)^2 =
      ∑ a, (m a : ℝ) * c a ^ 2 := by
  have he (i : TestIndex m) : coefficient A p i - coefficient A q i = c i.1 := by
    unfold coefficient
    rw [← sub_div,div_eq_iff (amplitude_pos A i).ne']
    unfold amplitudeAt
    rw [← A.pair c i,faceTest,faceTest,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro f hf
    rw [← hc f hf,lat_sub]
    simp [dot,charge]
    ring
  simp only [he]
  simp [TestIndex,Fintype.sum_sigma]

end Orientation.Joint

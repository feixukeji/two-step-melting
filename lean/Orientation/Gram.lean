import Orientation.Airy

/-! The simultaneous Gram bound. The geometric input consists only of
individual pairings, disjoint supports and squared norms of the Airy stresses. -/
noncomputable section
open Function
namespace Orientation

variable {ι : Type} [Fintype ι]

abbrev TestIndex (m : ι → ℕ) := (i : ι) × Fin (m i)

def combine (ρ : ι → Face → V) (c : ι → ℝ) (f : Face) := ∑ i, c i • ρ i f

structure AiryTests (F : Finset Face) (ρ : ι → Face → V) (m : ι → ℕ)
    (C₂ : ℝ) where
  χ : TestIndex m → T → ℝ
  D : TestIndex m → Finset Edge
  disj : Set.PairwiseDisjoint Set.univ D
  supp : ∀ i e, e ∉ D i → airyStress (χ i) e = 0
  bound : ∀ i, ∑ e ∈ D i, airyStress (χ i) e ^ 2 ≤ C₂
  own : ∀ i, 1 ≤ ∑ f ∈ F, dot (airyField (χ i) f) (ρ i.1 f)
  other : ∀ i j, j ≠ i.1 → ∑ f ∈ F, dot (airyField (χ i) f) (ρ j f) = 0

variable {F : Finset Face} {ρ : ι → Face → V} {m : ι → ℕ} {C₂ : ℝ}

lemma dot_combine (z : V) (c : ι → ℝ) (f : Face) :
    dot z (combine ρ c f) = ∑ i, c i * dot z (ρ i f) := by
  simp only [combine,dot,Prod.fst_sum,Prod.snd_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  exact Finset.sum_congr rfl (by intros; ring)

lemma AiryTests.pair (A : AiryTests F ρ m C₂) (c : ι → ℝ) (i : TestIndex m) :
    ∑ f ∈ F, dot (airyField (A.χ i) f) (combine ρ c f) =
      c i.1 * ∑ f ∈ F, dot (airyField (A.χ i) f) (ρ i.1 f) := by
  simp_rw [dot_combine]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  apply Fintype.sum_eq_single i.1
  intro j hj
  rw [A.other i j hj,mul_zero]

lemma AiryTests.one_test (A : AiryTests F ρ m C₂)
    (hs : ∀ j f, f ∉ F → ρ j f = 0)
    (c : ι → ℝ) (X : Edge → V) (hx : HasFiniteSupport X)
    (hc : ∀ f, curl X f = -combine ρ c f) (i : TestIndex m) :
    c i.1 ^ 2 ≤ C₂ * ∑ e ∈ A.D i, P X e ^ 2 := by
  have hp := airy_pairing (A.χ i) X hx _ hc
  have hf : support (fun f => dot (airyField (A.χ i) f) (combine ρ c f)) ⊆ ↑F := by
    intro f h
    by_contra hn
    exact h (by simp [combine,fun j => hs j f hn,dot])
  have he : support (fun e => airyStress (A.χ i) e * P X e) ⊆ ↑(A.D i) := by
    intro e h
    by_contra hn
    exact h (by simp [A.supp i e hn])
  rw [finsum_eq_sum_of_support_subset _ hf, finsum_eq_sum_of_support_subset _ he,
    A.pair] at hp
  have hsq := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) (A.own i) 2
  rw [one_pow] at hsq
  apply le_trans (le_mul_of_one_le_right (sq_nonneg (c i.1)) hsq)
  rw [← mul_pow,hp,neg_sq]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_right (A.bound i) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- (4.4) for any operator with the lifting property on the indicated
linear combinations. This formulation also allows a singular Gram matrix. -/
theorem gram_bound (A : AiryTests F ρ m C₂) (hC : 0 < C₂)
    (hs : ∀ j f, f ∉ F → ρ j f = 0)
    (U₀ : (Face → V) →ₗ[ℝ] (Edge → ℝ))
    (lift : ∀ c, ∃ X : Edge → V, HasFiniteSupport X ∧
      (∀ f, curl X f = -combine ρ c f) ∧ P X = U₀ (combine ρ c))
    (c : ι → ℝ) :
    C₂⁻¹ * (∑ i, (m i : ℝ) * c i ^ 2) ≤ ∑ᶠ e, U₀ (combine ρ c) e ^ 2 := by
  obtain ⟨X,hx,hc,hp⟩ := lift c
  rw [← hp,inv_mul_eq_div,div_le_iff₀ hC,mul_comm]
  let S := Finset.univ.biUnion A.D
  have hsub : support (fun e => P X e ^ 2) ⊆ ↑(S ∪ hx.toFinset) := by
    intro e he
    apply Finset.mem_union_right
    apply hx.mem_toFinset.mpr
    exact fun hz => he (by simp [P,dot,hz])
  rw [finsum_eq_sum_of_support_subset _ hsub]
  have hd : (↑(Finset.univ : Finset (TestIndex m)) : Set _).PairwiseDisjoint A.D := by
    simpa using A.disj
  calc
    _ = ∑ i : TestIndex m, c i.1 ^ 2 := by simp [TestIndex,Fintype.sum_sigma]
    _ ≤ ∑ i : TestIndex m, C₂ * ∑ e ∈ A.D i, P X e ^ 2 :=
      Finset.sum_le_sum fun i _ => A.one_test hs c X hx hc i
    _ = C₂ * ∑ e ∈ S, P X e ^ 2 := by rw [← Finset.mul_sum,Finset.sum_biUnion hd]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => sq_nonneg _) hC.le

end Orientation

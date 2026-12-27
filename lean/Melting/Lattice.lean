import Melting.Restriction

noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace Melting

private def triangleSum (f : ℤ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f ((i:ℤ)-j)

private lemma triangle_step (f : ℤ → ℝ) (n : ℕ) :
    triangleSum f (n+1) = triangleSum f n + ∑ z ∈ Finset.Icc (-(n:ℤ)) n, f z := by
  have hi : Finset.Icc (-(n:ℤ)) n = Finset.Ico (-(n:ℤ)) 0 ∪ Finset.Icc (0:ℤ) n := by
    ext i; simp; omega
  have h₁ : (∑ i ∈ Finset.range n, f ((i:ℤ)-n)) = ∑ z ∈ Finset.Ico (-(n:ℤ)) 0, f z := by
    apply Finset.sum_bij (fun (i : ℕ) _ => (i:ℤ)-n)
    · intro i hi; simp at *; omega
    · intros; omega
    · intro z hz; simp at hz; exact ⟨(z+n).toNat,by simp; omega,by omega⟩
    · intros; rfl
  have h₂ : (∑ j ∈ Finset.range (n+1), f ((n:ℤ)-j)) = ∑ z ∈ Finset.Icc (0:ℤ) n, f z := by
    apply Finset.sum_bij (fun (j : ℕ) _ => (n:ℤ)-j)
    · intro j hj; simp at *; omega
    · intros; omega
    · intro z hz; simp at hz; exact ⟨(n-z).toNat,by simp; omega,by omega⟩
    · intros; rfl
  rw [hi,Finset.sum_union (by rw [Finset.disjoint_left]; intro z; simp; omega),
    triangleSum,Finset.sum_range_succ,h₂,← h₁,← add_assoc,triangleSum,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_range_succ]

lemma lattice_nonneg {f : ℝ → ℝ} (hi : Integrable f) (hc : Continuous f)
    {K : ℝ} (hb : ∀ t, |f t| ≤ K) (hp : CosPositive f)
    (hs : Summable fun n : ℤ => f n) : 0 ≤ ∑' n : ℤ, f n := by
  let g := fun n : ℤ => f n
  have h₀ (n) : 0 ≤ triangleSum g n := by
    simpa [g,triangleSum] using translates_nonneg hi hc hb hp n
  by_contra! hh
  obtain ⟨c,hc₁,hc₂⟩ := exists_between hh
  have hl : Tendsto (fun n : ℕ => ∑ z ∈ Finset.Icc (-(n:ℤ)) n, g z)
      atTop (𝓝 (∑' n, g n)) := hs.hasSum.comp Finset.tendsto_Icc_neg
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds hc₁))
  have h (m : ℕ) : triangleSum g (N+m) ≤ triangleSum g N + m*c := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc,triangle_step,Nat.cast_succ]
      have he : (∑ z ∈ Finset.Icc (-((N+m:ℕ):ℤ)) ((N+m:ℕ):ℤ), g z) < c := hN _ (by omega)
      linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (triangleSum g N / (-c))
  linarith only [h m,h₀ (N+m),(div_lt_iff₀ (by linarith : 0 < -c)).mp hm]

variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] {μ : Measure G} [SFinite μ] {Γ : AddSubgroup G}
  {q : G → ℝ} {F L : G →+ ℝ}

def centered (μ : Measure G) (q : G → ℝ) (F : G →+ ℝ) (x : G) :=
  (∫ z, gauss q z ∂μ) * (gauss q x * wave F x) -
    (∫ z, gauss q z * wave F z ∂μ) * gauss q x

lemma centered_cos (h : CellLaw μ Γ) (hq : QuadraticLaw μ Γ q)
    (hf : Character Γ F) (hl : Measurable L) (hz : ∀ m ∈ Γ, L m = 0) (a : ℝ) :
    0 ≤ ∫ x, centered μ q F x * cos (a * L x) ∂μ := by
  have ht : Character Γ (a • L) := by
    refine ⟨measurable_const.mul hl,?_⟩
    intro m hm; exact ⟨0,by simp [hz m hm]⟩
  change 0 ≤ ∫ x, centered μ q F x * wave (a • L) x ∂μ
  simp only [centered,sub_mul,mul_assoc]
  have hi := ht.int_mul (hf.int_mul hq.integrable)
  simp only [mul_assoc] at hi
  rw [integral_sub (hi.const_mul _) ((ht.int_mul hq.integrable).const_mul _),
    integral_const_mul, integral_const_mul]
  simp_rw [← mul_assoc]
  exact sub_nonneg.mpr (covariance_cos h hq hf ht)

/-- A scalar marginal of the signed, centered density. The test identity
is just disintegration against the real coordinate L. -/
structure Marginal (μ : Measure G) (q : G → ℝ) (F L : G →+ ℝ) (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  bounded : ∃ K, ∀ t, |f t| ≤ K
  integrable : Integrable f
  slice : ∀ a : ℝ, (∫ t, f t * cos (a*t)) =
    ∫ x, centered μ q F x * cos (a * L x) ∂μ

theorem pin_real (h : CellLaw μ Γ) (hq : QuadraticLaw μ Γ q) (hf : Character Γ F)
    (hl : Measurable L) (hz : ∀ m ∈ Γ, L m = 0)
    {f : ℝ → ℝ} (hs : Marginal μ q F L f) : 0 ≤ f 0 := by
  obtain ⟨K,hb⟩ := hs.bounded
  apply at_zero_nonneg hs.integrable hs.continuous hb
  intro a; rw [hs.slice]; exact centered_cos h hq hf hl hz a

theorem restrict_lattice (h : CellLaw μ Γ) (hq : QuadraticLaw μ Γ q) (hf : Character Γ F)
    (hl : Measurable L) (hz : ∀ m ∈ Γ, L m = 0)
    {f : ℝ → ℝ} (hs : Marginal μ q F L f) (hi : Summable fun n : ℤ => f n) :
    0 ≤ ∑' n : ℤ, f n := by
  obtain ⟨K,hb⟩ := hs.bounded
  refine lattice_nonneg hs.integrable hs.continuous hb ?_ hi
  intro a; rw [hs.slice]; exact centered_cos h hq hf hl hz a

end Melting

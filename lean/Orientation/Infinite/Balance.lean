import Orientation.Infinite.Exchange

/-! Only edges and faces meeting Λ can change. The detailed balance identity
uses extended nonnegative core energies, so a forbidden array gives a zero
weight on both sides without any subtraction of infinities. -/
noncomputable section
open MeasureTheory Real Filter
open scoped ENNReal
namespace Orientation.Infinite
variable {Λ Δ : Region} {w : Core} {w₀ β : ℝ}

lemma outer_B (s : State) (p : Sample Λ) {e : Edge} (he : e ∉ edges Λ) :
    B (fill Λ s p) e = B s e := by
  have h := he
  rw [edge_mem_iff,not_or] at h
  simp [B,u,d,fill,h,he]

lemma outer_q (s : State) (p : Sample Λ) {f : Face} (hf : f ∉ faces Λ) :
    q (fill Λ s p) f = q s f := by
  have h := inactive_curl ((fill Λ s p).2 - s.2) (by
    intro e he; simp [fill,he]) f hf
  apply sub_eq_zero.mp
  rw [← h]
  simp only [q,curl,Pi.sub_apply]
  split <;> abel

lemma permitted (hw : admissibleCore w₀ w) (p : Sample Δ)
    (h : density Δ w β 0 0 0 p ≠ 0) : ∀ f, w (q (fill Δ 0 p) f) ≠ ⊤ := by
  intro f
  by_cases hf : f ∈ faces Δ
  · have hc : cores Δ w (fill Δ 0 p) ≠ ⊤ := fun he => h (by simp [density,weight,he])
    exact ENNReal.sum_ne_top.mp hc f hf
  rw [outer_q 0 p hf]
  exact vacuum_allowed hw f

private def W (β e : ℝ) (c : ℝ≥0∞) := if c = ⊤ then (0:ℝ) else exp (-β*(e+c.toReal))

private lemma W_mul (x y : ℝ) (u v : ℝ≥0∞) :
    W β x u * W β y v = W β (x+y) (u+v) := by
  by_cases hu : u = ⊤
  · simp [W,hu]
  by_cases hv : v = ⊤
  · simp [W,hv]
  simp only [W,hu,hv,ENNReal.add_ne_top.mpr ⟨hu,hv⟩,↓reduceIte,← exp_add,ENNReal.toReal_add hu hv]
  congr 1
  ring

private lemma sum_swap {ι M : Type} [DecidableEq ι] [AddCommMonoid M] {D E : Finset ι}
    (h : D ⊆ E) (g k : ι → M) (he : ∀ i, i ∉ D → g i = k i) :
    ∑ i ∈ E, g i + ∑ i ∈ D, k i = ∑ i ∈ E, k i + ∑ i ∈ D, g i := by
  have hh : ∑ i ∈ E \ D, g i = ∑ i ∈ E \ D, k i :=
    Finset.sum_congr rfl fun i hi => he i (Finset.mem_sdiff.mp hi).2
  rw [← Finset.sum_sdiff h,← Finset.sum_sdiff h,hh]
  ac_rfl

lemma balance (h : Λ ⊆ Δ) (w : Core) (β : ℝ) (s : State) (p : Sample Λ) :
    weight Δ w β 0 0 (fill Λ s p) * weight Λ w β 0 0 s =
    weight Δ w β 0 0 s * weight Λ w β 0 0 (fill Λ s p) := by
  have he : elastic Δ 0 0 (fill Λ s p) + elastic Λ 0 0 s =
      elastic Δ 0 0 s + elastic Λ 0 0 (fill Λ s p) := by
    unfold elastic
    rw [← add_div,← add_div]
    congr 1
    exact sum_swap (edge_sub h) _ _ (fun i hi => by simp only [P,outer_B s p hi])
  have hc : cores Δ w (fill Λ s p) + cores Λ w s =
      cores Δ w s + cores Λ w (fill Λ s p) :=
    sum_swap (face_sub h) _ _ (fun i hi => by rw [outer_q s p hi])
  unfold weight
  change W β _ _ * W β _ _ = W β _ _ * W β _ _
  rw [W_mul,W_mul,he,hc]

def pairWeight (Δ Λ : Region) (w : Core) (β : ℝ) (z : Sample Δ × Sample Λ) :=
  density Δ w β 0 0 0 z.1 * density Λ w β 0 0 (fill Δ 0 z.1) z.2 /
    mass Λ w β 0 0 (fill Δ 0 z.1)

lemma pair_exchange (h : Λ ⊆ Δ) (w : Core) (β : ℝ) (z : Sample Δ × Sample Λ) :
    pairWeight Δ Λ w β (exchange z) = pairWeight Δ Λ w β z := by
  have hm (s : State) (p : Sample Λ) : mass Λ w β 0 0 (fill Λ s p) = mass Λ w β 0 0 s := by
    simp only [mass,density,fill_fill]
  simp only [pairWeight,density,exchange,fill_sub h,fill_fill,fill_self,hm,balance h]

lemma cont_free (D : Region) : Continuous (fill D 0) :=
  (cont_fill D).comp (continuous_const.prodMk continuous_id)

lemma pair_meas (Δ Λ : Region) (w : Core) (β : ℝ) :
    Measurable (pairWeight Δ Λ w β) := by
  have hm : Measurable (fun z : Sample Δ × Sample Λ => fill Δ 0 z.1) := (cont_free Δ).measurable.comp measurable_fst
  exact (((measurable_density Δ 0 0 0 w β).comp measurable_fst).mul
    ((cont_dens Λ w β).measurable.comp (hm.prodMk measurable_snd))).div
      ((meas_mass Λ w β).comp hm)

lemma pair_int (Δ Λ : Region) (hw : admissibleCore w₀ w) (hb : 0 < β) :
    Integrable (pairWeight Δ Λ w β) ((reference Δ).prod (reference Λ)) ∧
      ∀ p, (∫ r, pairWeight Δ Λ w β (p,r) ∂reference Λ) = density Δ w β 0 0 0 p := by
  have hi (p : Sample Δ) : (∫ r, pairWeight Δ Λ w β (p,r) ∂reference Λ) =
      density Δ w β 0 0 0 p := by
    simp only [pairWeight,integral_div,integral_const_mul]
    by_cases hp : density Δ w β 0 0 0 p = 0
    · simp [hp]
    exact mul_div_cancel_right₀ _ (mass_pos Λ 0 0 _ hw hb (permitted hw p hp)).ne'
  refine ⟨(integrable_prod_iff (pair_meas Δ Λ w β).aestronglyMeasurable).mpr ⟨?_,?_⟩,hi⟩
  · filter_upwards with p
    simp only [pairWeight]
    exact ((integrable_density Λ 0 0 _ hw hb).const_mul _).div_const _
  · have hn (z : Sample Δ × Sample Λ) : ‖pairWeight Δ Λ w β z‖ = pairWeight Δ Λ w β z :=
      Real.norm_of_nonneg (div_nonneg (mul_nonneg (density_nonneg _ _ _ _ _ _ _)
        (density_nonneg _ _ _ _ _ _ _)) (integral_nonneg (density_nonneg _ _ _ _ _ _)))
    simp only [hn,hi]
    exact integrable_density Δ 0 0 0 hw hb

end Orientation.Infinite

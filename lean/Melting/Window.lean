import Melting.AddSquares
import Orientation.Joint.Average
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Gaussian windows on an arbitrary CellLaw. Adapted from
Orientation.Joint.Window and Orientation.Joint.Transfer. -/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace Melting.Window
set_option linter.unusedSectionVars false
variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] {μ : Measure G} [SFinite μ] [NeZero μ] {Γ : AddSubgroup G}

structure Data (μ : Measure G) (Γ : AddSubgroup G) where
  cost : G → ℝ
  nonneg : ∀ x, 0 ≤ cost x
  law : CellLaw μ Γ
  quad : ∀ t : ℝ, 0 < t → QuadraticLaw μ Γ (fun x => t * cost x)

variable (H : Data μ Γ)
def window (t : ℝ) (x : G) := exp (-t * H.cost x)

lemma window_gauge (t : ℝ) (m) (hm : m ∈ Γ) (x) : window H t (m+x) = window H t x := by
  have h := (H.quad 1 one_pos).gauge m hm x
  simp only [one_mul] at h; rw [window,h]; rfl

lemma window_eq (t : ℝ) : window H t = gauss (fun x => t * H.cost x) := by
  funext x; simp [gauss,window]

lemma window_measurable (t : ℝ) : Measurable (window H t) := by
  have h := (H.quad 1 one_pos).meas
  simp only [one_mul] at h
  exact (measurable_const.mul h).exp

lemma window_integrable {t : ℝ} (ht : 0 < t) : Integrable (window H t) μ := by
  rw [window_eq]; exact (H.quad t ht).integrable

lemma window_pos {t : ℝ} (ht : 0 < t) : 0 < ∫ x, window H t x ∂μ := by
  rw [window_eq]; exact gauss_pos (H.quad t ht)

lemma window_le {t : ℝ} (ht : 0 < t) (x : G) : window H t x ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (H.nonneg _))

lemma window_square (t : ℝ) (x : G) : window H t x ^ 2 = window H (2*t) x := by
  rw [pow_two,window,← exp_add,window]; congr 1; ring

lemma window_pair (t : ℝ) (x y : G) :
    2 * window H t x * window H t y ≤ window H t (x+y) + window H t (-x+y) := by
  have hq := (H.quad 1 one_pos).par y x
  simp only [one_mul] at hq
  have eq : H.cost (x+y) + H.cost (-x+y) = 2*H.cost x + 2*H.cost y := by
    rw [add_comm x y,← sub_eq_neg_add,hq,add_comm]
  have h : (window H t x * window H t y)^2 = window H t (x+y) * window H t (-x+y) := by
    simp only [window,pow_two,← exp_add]; congr 1
    linarith only [congrArg (fun a => t*a) eq]
  apply (sq_le_sq₀ (by unfold window; positivity) (by unfold window; positivity)).mp
  nlinarith only [sq_nonneg (window H t (x+y) - window H t (-x+y)),h]

def overlap (t : ℝ) (x : G) :=
  (∫ y, window H t y * window H t (x+y) ∂μ) / ∫ y, window H (2*t) y ∂μ

lemma window_product {t : ℝ} (ht : 0 < t) (x : G) :
    Integrable (fun y => window H t y * window H t (x+y)) (μ) := by
  refine (window_integrable H ht).mono' ((window_measurable H t).mul
    ((window_measurable H t).comp (measurable_const.add measurable_id))
    |>.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  rw [norm_mul,Real.norm_eq_abs (window H t (x+y)),abs_of_pos (show 0 < window H t (x+y) from exp_pos _)]
  rw [Real.norm_eq_abs,abs_of_pos (show 0 < window H t y from exp_pos _)]
  exact mul_le_of_le_one_right (show 0 ≤ window H t y from exp_nonneg _) (window_le H ht _)

theorem overlap_bounds {t : ℝ} (ht : 0 < t) (x : G) :
    window H t x ≤ overlap H t x ∧ overlap H t x ≤ 1 := by
  let Z := ∫ y, window H (2*t) y ∂μ
  have hp : 0 < Z := window_pos H (by positivity)
  have hi := window_integrable H (show 0 < 2*t by positivity)
  have he : (∫ y, window H t y * window H t (-x+y) ∂μ) =
      ∫ y, window H t y * window H t (x+y) ∂μ := by
    rw [← H.law.shift (fun y => window H t y * window H t (-x+y))
      (by intro m hm p; rw [window_gauge H _ m hm,add_left_comm,window_gauge H _ m hm]) x]
    simp only [neg_add_cancel_left,mul_comm (window H t (x+_))]
  unfold overlap
  rw [le_div_iff₀ hp,div_le_iff₀ hp,one_mul]
  constructor
  · have h := integral_mono (hi.const_mul (2*window H t x))
      ((window_product H ht x).add (window_product H ht (-x))) (fun y => by
        simp only [Pi.add_apply]
        rw [← window_square]
        linarith only [mul_le_mul_of_nonneg_left (window_pair H t x y)
          (show 0 ≤ window H t y from exp_nonneg _)])
    simp only [Pi.add_apply] at h
    rw [integral_add (window_product H ht x) (window_product H ht (-x)),integral_const_mul,he] at h
    linarith only [h]
  · have h := integral_mono ((window_product H ht x).const_mul 2)
      (hi.add (H.law.shiftInt _ (window_gauge H _) x hi)) (fun y => by
        simp only [Pi.add_apply]
        rw [← window_square,← window_square]
        nlinarith [sq_nonneg (window H t y - window H t (x+y))])
    simp only [Pi.add_apply] at h
    rw [integral_const_mul,integral_add hi (H.law.shiftInt _ (window_gauge H _) x hi),
      H.law.shift _ (window_gauge H _) x] at h
    linarith only [h]


variable {f : G → ℝ}

private lemma add_meas : Measurable (fun z : G × G => z.1+z.2) := by
  exact measurable_fst.add measurable_snd


private lemma overlap_measurable (t : ℝ) : Measurable (overlap H t) := by
  have h : Measurable (fun z : G × G => window H t z.2 * window H t (z.1+z.2)) :=
    ((window_measurable H t).comp measurable_snd).mul
      ((window_measurable H t).comp (add_meas (G := G)))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.div_const _

private lemma window_times {X : Type} [MeasurableSpace X] {ν : Measure X} {F : X → ℝ}
    {a : X → G} {t : ℝ} (ht : 0 < t) (ha : Measurable a) (hi : Integrable F ν) :
    Integrable (fun x => window H t (a x) * F x) ν := by
  refine hi.norm.mono' (((window_measurable H t).comp ha).aestronglyMeasurable.mul
    hi.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  change ‖window H t (a x) * F x‖ ≤ ‖F x‖
  rw [norm_mul,Real.norm_eq_abs (window H _ _),abs_of_pos (show 0 < window H t (a x) from exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (window_le H ht _)

lemma positive_overlap (hi : Integrable f μ)
    (hg : ∀ m ∈ Γ, ∀ p, f (m+p) = f p) (he : ∀ p, f (-p) = f p)
    (hs : ∀ n : ℕ, ∀ x : Fin n → G, 0 ≤ ∑ i, ∑ j, f (x i - x j))
    {t : ℝ} (ht : 0 < t) : 0 ≤ ∫ p, overlap H t p * f p ∂μ := by
  have hw := window_integrable H ht
  have hsub (x : G) : Integrable (fun y => window H t y * f (y-x)) μ := by
    have h := H.law.shiftInt f hg (-x) hi
    simpa only [id_eq,sub_eq_neg_add] using window_times H ht measurable_id h
  have hswap (x : G) :
      window H t x * (∫ y, window H t y * f (y-x) ∂μ) =
        ∫ y, window H t (y+x) * (window H t x * f y) ∂μ := by
    have hh : ∀ m ∈ Γ, ∀ y, window H t (m+y) * f (m+y-x) =
        window H t y * f (y-x) := by
      intro m hm y
      rw [window_gauge H _ m hm,add_sub_assoc,hg _ hm]
    rw [← H.law.shift (fun y => window H t y * f (y-x)) hh x,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      dsimp only
      rw [add_sub_cancel_left,add_comm x y,mul_left_comm])
  have hprod : Integrable (fun z : G × G =>
      window H t (z.2+z.1) * (window H t z.1 * f z.2)) (μ.prod μ) :=
    window_times H ht ((add_meas (G := G)).comp measurable_swap) (hw.mul_prod hi)
  have houter : Integrable (fun x => window H t x * ∫ y, window H t y * f (y-x) ∂μ) μ := by
    simp_rw [hswap]
    exact hprod.integral_prod_left
  have ha := Orientation.Joint.average (fun x y => f (y-x)) (window H t)
    (fun _ => exp_nonneg _) hw (window_pos H ht) (fun x y => by rw [← he (y-x),neg_sub])
    (f 0) (by simp) (fun n x => by rw [Finset.sum_comm]; exact hs n x) hsub houter
  change 0 ≤ ∫ x, window H t x * (∫ y, window H t y * f (y-x) ∂μ) ∂μ at ha
  simp_rw [hswap] at ha
  rw [integral_integral_swap hprod] at ha
  have hh (x y : G) : window H t (y+x) * (window H t x * f y) =
      window H t x * window H t (y+x) * f y := by ring
  simp_rw [hh,integral_mul_const] at ha
  unfold overlap
  simp_rw [div_mul_eq_mul_div,integral_div]
  exact div_nonneg ha (window_pos H (by positivity)).le

include H in
theorem positive_integral (hm : Measurable f) (hi : Integrable f μ)
    (hg : ∀ m ∈ Γ, ∀ p, f (m+p) = f p) (he : ∀ p, f (-p) = f p)
    (hs : ∀ n : ℕ, ∀ x : Fin n → G, 0 ≤ ∑ i, ∑ j, f (x i - x j)) :
    0 ≤ ∫ p, f p ∂μ := by
  have ht : Tendsto (fun t : ℝ => ∫ p, overlap H t p * f p ∂μ)
      (𝓝[>] 0) (𝓝 (∫ p, f p ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun p => ‖f p‖)
    · exact Eventually.of_forall fun t => ((overlap_measurable H t).mul hm).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Eventually.of_forall fun x => by
        have h := overlap_bounds H (show 0 < t from ht) x
        rw [norm_mul,Real.norm_eq_abs (overlap H _ _),abs_of_nonneg ((exp_nonneg _).trans h.1)]
        exact mul_le_of_le_one_left (norm_nonneg _) h.2
    · exact hi.norm
    · apply Eventually.of_forall
      intro p
      have hh : Tendsto (fun t => window H t p) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun t => window H t p) := by unfold window; fun_prop
        simpa [window] using (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
      have hl : Tendsto (fun t => overlap H t p) (𝓝[>] 0) (𝓝 1) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds
          (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (overlap_bounds H ht p).1)
          (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (overlap_bounds H ht p).2)
      simpa using hl.mul_const (f p)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact positive_overlap H hi hg he hs ht

end Melting.Window

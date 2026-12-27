import Orientation.Joint.Average

/-! A broad Gaussian on the quotient, written in the original sample coordinates. -/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace Orientation.Joint

variable {Λ : Region}

def elong (p : Sample Λ) (e : Edge) := P (B (fill Λ 0 p)) e
def charge (p : Sample Λ) (f : Face) := q (fill Λ 0 p) f

lemma charge_sub (x y : Sample Λ) (f : Face) : charge (x-y) f = charge x f - charge y f := by
  have h (e : Edge) : (fill Λ 0 (x-y)).2 e = (fill Λ 0 x).2 e - (fill Λ 0 y).2 e := by
    by_cases he : e ∈ edges Λ <;> simp [fill,he]
  simp only [charge,q,curl,h]
  split <;> abel

lemma elong_sub (x y : Sample Λ) (e : Edge) : elong (x-y) e = elong x e - elong y e := by
  have h (i : T) : u (fill Λ 0 (x-y)) i = u (fill Λ 0 x) i - u (fill Λ 0 y) i := by
    by_cases hi : i ∈ Λ <;> ext <;> simp [u,cart,fill,hi] <;> ring
  have hs : (fill Λ 0 (x-y)).2 e = (fill Λ 0 x).2 e - (fill Λ 0 y).2 e := by
    by_cases he : e ∈ edges Λ <;> simp [fill,he]
  simp [elong,P,B,d,h,hs,dot]
  ring

def wideCore : Core := fun m => ENNReal.ofReal (sq (lat m))

lemma wide_admissible : admissibleCore 1 wideCore := by
  refine ⟨zero_lt_one,by simp [wideCore],fun m => ?_,fun m => by simp [wideCore]⟩
  simp [wideCore,lattice_square]

def cost (p : Sample Λ) :=
  (∑ e ∈ edges Λ, elong p e ^ 2) / 2 + ∑ f ∈ faces Λ, sq (lat (charge p f))

def window (t : ℝ) (p : Sample Λ) := exp (-t * cost p)

lemma window_eq (Λ : Region) (t : ℝ) :
    (window t : Sample Λ → ℝ) = density Λ wideCore t 0 0 0 := by
  funext p
  rw [density,weight_factor,window,cost,mul_add,exp_add,Finset.mul_sum,exp_sum]
  simp [elastic,elong,atom,wideCore,ENNReal.toReal_ofReal (sq_nonneg' _),charge]

lemma window_gauge (t : ℝ) (m : SiteShift Λ) (p : Sample Λ) :
    window t (gauge Λ m+p) = window t p := by rw [window_eq,gauge_density]

lemma window_measurable (Λ : Region) (t : ℝ) : Measurable (window (Λ := Λ) t) := by
  rw [window_eq]; exact measurable_density _ _ _ _ _ _

lemma window_integrable (Λ : Region) {t : ℝ} (ht : 0 < t) :
    Integrable (window t) (reference Λ) := by
  rw [window_eq]; exact integrable_density _ _ _ _ wide_admissible ht

lemma window_pos (Λ : Region) {t : ℝ} (ht : 0 < t) : 0 < ∫ p, window t p ∂reference Λ := by
  rw [window_eq]; exact mass_pos _ _ _ _ wide_admissible ht (vacuum_allowed wide_admissible)

lemma window_le {t : ℝ} (ht : 0 < t) (p : Sample Λ) : window t p ≤ 1 := by
  apply exp_le_one_iff.mpr
  have hc : 0 ≤ cost p := add_nonneg (div_nonneg
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
    (Finset.sum_nonneg fun _ _ => sq_nonneg' _)
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hc

lemma window_square (t : ℝ) (p : Sample Λ) : window t p ^ 2 = window (2*t) p := by
  rw [pow_two,window,← exp_add,window]
  congr 1
  ring

lemma window_pair (t : ℝ) (x y : Sample Λ) :
    2 * window t x * window t y ≤ window t (x+y) + window t (-x+y) := by
  have H : cost (x+y) + cost (-x+y) = 2 * cost x + 2 * cost y := by
    have he (e : Edge) : elong (x+y) e = elong x e + elong y e := by
      have h := elong_sub (x+y) y e
      rw [add_sub_cancel_right] at h
      linarith
    have hq (f : Face) : charge (x+y) f = charge x f + charge y f := by
      have h := charge_sub (x+y) y f
      rw [add_sub_cancel_right] at h
      exact (sub_eq_iff_eq_add.mp h.symm)
    rw [show -x+y = y-x by abel]
    unfold cost
    rw [add_add_add_comm,mul_add,mul_add,add_add_add_comm (2 * (_ / 2)),← add_div,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    congr 1
    · rw [← mul_div_assoc,← mul_div_assoc,← add_div,Finset.mul_sum,Finset.mul_sum,
        ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [he,elong_sub]; ring
    · rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp [hq,charge_sub,sq,dot]; ring
  have h : (window t x * window t y)^2 = window t (x+y) * window t (-x+y) := by
    simp only [window,pow_two,← exp_add]
    congr 1
    linarith only [congrArg (fun a => t*a) H]
  apply (sq_le_sq₀ (by unfold window; positivity) (by unfold window; positivity)).mp
  nlinarith only [sq_nonneg (window t (x+y) - window t (-x+y)),h]

def overlap (t : ℝ) (x : Sample Λ) :=
  (∫ y, window t y * window t (x+y) ∂reference Λ) / ∫ y, window (2*t) y ∂reference Λ

lemma window_product {t : ℝ} (ht : 0 < t) (x : Sample Λ) :
    Integrable (fun y => window t y * window t (x+y)) (reference Λ) := by
  refine (window_integrable Λ ht).mono' ((window_measurable Λ t).mul
    ((window_measurable Λ t).comp (continuous_const.add continuous_id).measurable)
    |>.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  rw [norm_mul,Real.norm_eq_abs (window t (x+y)),abs_of_pos (show 0 < window t (x+y) from exp_pos _)]
  rw [Real.norm_eq_abs,abs_of_pos (show 0 < window t y from exp_pos _)]
  exact mul_le_of_le_one_right (show 0 ≤ window t y from exp_nonneg _) (window_le ht _)

theorem overlap_bounds {t : ℝ} (ht : 0 < t) (x : Sample Λ) :
    window t x ≤ overlap t x ∧ overlap t x ≤ 1 := by
  let Z := ∫ y, window (2*t) y ∂reference Λ
  have hp : 0 < Z := window_pos Λ (by positivity)
  have hi := window_integrable Λ (show 0 < 2*t by positivity)
  have he : (∫ y, window t y * window t (-x+y) ∂reference Λ) =
      ∫ y, window t y * window t (x+y) ∂reference Λ := by
    rw [← shift_integral (fun y => window t y * window t (-x+y))
      (by intro m p; rw [window_gauge,add_left_comm,window_gauge]) x]
    simp only [neg_add_cancel_left,mul_comm (window t (x+_))]
  unfold overlap
  rw [le_div_iff₀ hp,div_le_iff₀ hp,one_mul]
  constructor
  · have h := integral_mono (hi.const_mul (2*window t x))
      ((window_product ht x).add (window_product ht (-x))) (fun y => by
        simp only [Pi.add_apply]
        rw [← window_square]
        linarith only [mul_le_mul_of_nonneg_left (window_pair t x y)
          (show 0 ≤ window t y from exp_nonneg _)])
    simp only [Pi.add_apply] at h
    rw [integral_add (window_product ht x) (window_product ht (-x)),integral_const_mul,he] at h
    linarith only [h]
  · have h := integral_mono ((window_product ht x).const_mul 2)
      (hi.add (shift_integrable _ (window_gauge _) x hi)) (fun y => by
        simp only [Pi.add_apply]
        rw [← window_square,← window_square]
        nlinarith [sq_nonneg (window t y - window t (x+y))])
    simp only [Pi.add_apply] at h
    rw [integral_const_mul,integral_add hi (shift_integrable _ (window_gauge _) x hi),
      shift_integral _ (window_gauge _) x] at h
    linarith only [h]

end Orientation.Joint

import Orientation.Joint.Jet

/-! A C¹ ramp from the second difference of the square of the positive part. -/
noncomputable section
open Real
namespace Orientation.Joint

def hinge (x : ℝ) := max 0 x

private lemma hinge_lip (x y : ℝ) : |hinge y - hinge x| ≤ |y-x| := by
  unfold hinge
  rw [abs_le]
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy <;>
    simp only [max_eq_right,max_eq_left,hx,hy] <;>
    constructor <;> linarith [le_abs_self (y-x),neg_le_abs (y-x),abs_nonneg (y-x)]

private lemma hinge_err (x y : ℝ) :
    |hinge y ^2 - hinge x ^2 - 2 * hinge x * (y-x)| ≤ (y-x)^2 := by
  unfold hinge
  rw [abs_le]
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy <;>
    simp only [max_eq_right,max_eq_left,hx,hy] <;> constructor <;>
    nlinarith [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]

def ramp (s x : ℝ) :=
  (hinge x ^ 2 - 2*hinge (x-s)^2 + hinge (x-2*s)^2)/(2*s^2)
def rate (s x : ℝ) :=
  (hinge x - 2*hinge (x-s) + hinge (x-2*s))/s^2

variable {s x : ℝ}

lemma ramp_low (hs : 0 < s) (h : x ≤ 0) : ramp s x = 0 ∧ rate s x = 0 := by
  simp [ramp,rate,hinge,max_eq_left h,max_eq_left (show x-s ≤ 0 by linarith),
    max_eq_left (show x-2*s ≤ 0 by linarith)]

lemma ramp_high (hs : 0 < s) (h : 2*s ≤ x) : ramp s x = 1 ∧ rate s x = 0 := by
  simp only [ramp,rate,hinge,max_eq_right (show 0 ≤ x by linarith),
    max_eq_right (show 0 ≤ x-s by linarith),max_eq_right (show 0 ≤ x-2*s by linarith)]
  constructor <;> field_simp <;> ring

lemma ramp_bounds (hs : 0 < s) (x : ℝ) :
    |ramp s x| ≤ 1 ∧ |rate s x| ≤ 1/s := by
  by_cases h : x ≤ 0
  · rw [(ramp_low hs h).1,(ramp_low hs h).2,abs_zero]; exact ⟨zero_le_one,by positivity⟩
  by_cases h' : 2*s ≤ x
  · rw [(ramp_high hs h').1,(ramp_high hs h').2,abs_zero,abs_one]; exact ⟨le_rfl,by positivity⟩
  rw [ramp,rate,abs_div,abs_div,abs_of_pos (by positivity : 0 < 2*s^2),
    abs_of_pos (by positivity : 0 < s^2),div_le_iff₀ (by positivity),div_le_iff₀ (by positivity),
    one_mul,div_mul_eq_mul_div,one_mul,show s^2/s = s by field_simp,abs_le,abs_le]
  simp only [hinge,max_eq_left (show x-2*s ≤ 0 by linarith),
    max_eq_right (show 0 ≤ x by linarith)]
  rcases le_total 0 (x-s) with hh|hh
  · rw [max_eq_right hh]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith [sq_nonneg (x-2*s),sq_nonneg (x-s)]
  · rw [max_eq_left hh]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith

lemma rate_lip (hs : 0 < s) (x y : ℝ) :
    |rate s y - rate s x| ≤ 4/s^2 * |y-x| := by
  rw [rate,rate,← sub_div,abs_div,abs_of_pos (by positivity : 0 < s^2),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have h (t : ℝ) : |hinge (y-t) - hinge (x-t)| ≤ |y-x| := by
    simpa using hinge_lip (x-t) (y-t)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (h s),abs_le.mp (h (2*s)),abs_le.mp (hinge_lip x y)]

lemma ramp_err (hs : 0 < s) (x y : ℝ) :
    |ramp s y - ramp s x - rate s x * (y-x)| ≤ 4/s^2 * (y-x)^2 := by
  let e (t : ℝ) := hinge (y-t)^2 - hinge (x-t)^2 - 2*hinge (x-t)*(y-x)
  have he (t : ℝ) : |e t| ≤ (y-x)^2 := by simpa [e] using hinge_err (x-t) (y-t)
  rw [show ramp s y - ramp s x - rate s x * (y-x) =
        (e 0 - 2*e s + e (2*s))/(2*s^2) by
        unfold ramp rate e; rw [sub_zero,sub_zero]; field_simp; ring,
    abs_div,abs_of_pos (by positivity : 0 < 2*s^2),div_le_iff₀ (by positivity),abs_le,
    show 4/s^2*(y-x)^2*(2*s^2) = 8*(y-x)^2 by field_simp; ring]
  constructor <;> linarith only [abs_le.mp (he 0),abs_le.mp (he s),abs_le.mp (he (2*s)),
    sq_nonneg (y-x)]

def rampJet (o : T) (s : ℝ) (l : Slope) : Jet := fun x =>
  (ramp s (4*s + l (x-o)),rate s (4*s + l (x-o)) • l)

theorem ramp_band (o : T) (hs : 0 < s) (l : Slope) (hl : ∀ x, |l x| ≤ ‖x‖) :
    Band o s (rampJet o s l) (64*(4/s^2)) := by
  let t (x : T) := 4*s + l (x-o)
  have he (x y : T) : t y - t x = l (y-x) := by simp [t,map_sub]
  apply Band.of_estimates hs.le (by positivity)
  · constructor
    · intro x y _ _
      have h := ramp_err hs (t x) (t y)
      rw [he] at h
      apply h.trans
      rw [dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by simpa using hl (y-x))) (by positivity)
    · intro x y _ _ a
      have h := rate_lip hs (t x) (t y)
      rw [he] at h
      simp only [rampJet,AddMonoidHom.smul_apply,smul_eq_mul,← sub_mul]
      rw [dist_eq_norm]
      exact bound_mul (h.trans (mul_le_mul_of_nonneg_left (hl _) (by positivity))) (hl a)
  · intro x _
    apply (ramp_bounds hs _).1.trans
    field_simp
    norm_num
  · intro x _ a
    simp only [rampJet,AddMonoidHom.smul_apply,smul_eq_mul]
    apply (bound_mul (ramp_bounds hs _).2 (hl a)).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    field_simp
    norm_num

end Orientation.Joint

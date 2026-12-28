import Melting.Fine.Transverse

/-! Control all entries using the two diagonal components in the frame
parallel and perpendicular to a wave vector. -/
noncomputable section
open Orientation Real Finset
namespace Melting.Fine

def mixed (M : Mat) (x y : V) : ℂ :=
  ∑ i, ∑ j, (coord x i : ℂ) * M i j * (coord y j : ℂ)

private lemma nonneg_form {C : ℝ} {M : Mat} (hm : MatrixBound M C) (x y : V)
    (t : ℂ) :
    let z := star t * t * component M x + component M y +
      star t * mixed M x y + t * mixed M y x
    z.im = 0 ∧ 0 ≤ z.re := by
  let u := t • realPol x + realPol y
  have he : form M u = star t * t * component M x + component M y +
        star t * mixed M x y + t * mixed M y x := by
    simp [form,u,component,mixed,realPol,Fin.sum_univ_two]
    ring
  have h : (form M u).im = 0 ∧ 0 ≤ (form M u).re := ⟨(hm u).1,(hm u).2.1⟩
  rwa [he] at h

private lemma four_tests {a b u v : ℂ}
    (h : ∀ t : ℂ, let z := star t*t*a + b + star t*u + t*v
                  z.im = 0 ∧ 0 ≤ z.re) {r B : ℝ} (hr : 0 < r)
    (ha : a.re ≤ B) (hb : b.re ≤ B*r^2) :
    ‖u‖ ≤ 2*B*r ∧ ‖v‖ ≤ 2*B*r := by
  have h₁ := h r
  have h₂ := h (-r)
  have h₃ := h (r*Complex.I)
  have h₄ := h (-(r*Complex.I))
  simp [Complex.mul_re,Complex.mul_im] at h₁ h₂ h₃ h₄
  have bound (x y : ℝ) (hx : |x| ≤ B*r) (hy : |y| ≤ B*r)
      (z : ℂ) (hz : z.re = x) (hz' : z.im = y) : ‖z‖ ≤ 2*B*r := by
    rw [← hz] at hx
    rw [← hz'] at hy
    linarith only [hx,hy,Complex.norm_le_abs_re_add_abs_im z]
  have hbr : B*r^2 ≥ r^2*a.re := mul_le_mul_of_nonneg_left ha (sq_nonneg _) |>.trans_eq
    (mul_comm _ _)
  constructor
  · apply bound _ _ _ _ _ rfl rfl
    all_goals rw [abs_le]; constructor <;> apply le_of_mul_le_mul_left _ hr <;>
      linarith only [h₁,h₂,h₃,h₄,hbr,hb]
  · apply bound _ _ _ _ _ rfl rfl
    all_goals rw [abs_le]; constructor <;> apply le_of_mul_le_mul_left _ hr <;>
      linarith only [h₁,h₂,h₃,h₄,hbr,hb]

lemma coord_small {x : V} (hx : Orientation.sq x = 1) (i : Axis) : |coord x i| ≤ 1 := by
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs]
  simp only [Orientation.sq,dot] at hx
  unfold coord; split <;> nlinarith [sq_nonneg x.1,sq_nonneg x.2]

lemma unit_J {x : V} (hx : Orientation.sq x = 1) : Orientation.sq (J x) = 1 := by
  simpa [Orientation.sq,J,dot,add_comm] using hx

lemma frame_identity {x : V} (hx : Orientation.sq x = 1) (M : Mat) (i j : Axis) :
    M i j = component M x * coord x i * coord x j +
      (mixed M x (J x) * coord x i * coord (J x) j +
       mixed M (J x) x * coord (J x) i * coord x j +
       component M (J x) * coord (J x) i * coord (J x) j) := by
  have he : (x.1:ℂ)*x.1 + (x.2:ℂ)*x.2 = 1 := by
    exact_mod_cast (show x.1*x.1+x.2*x.2 = 1 from hx)
  have hh := congrArg (fun z : ℂ => z^2) he
  fin_cases i <;> fin_cases j <;>
    simp [component,mixed,Fin.sum_univ_two,coord,J] <;>
    first | linear_combination -M 0 0 * hh | linear_combination -M 0 1 * hh |
      linear_combination -M 1 0 * hh | linear_combination -M 1 1 * hh

lemma frame_bound {C B r : ℝ} {M : Mat} {x : V} (hx : Orientation.sq x = 1)
    (hm : MatrixBound M C) (hr : 0 < r) (hc : (component M x).re ≤ B)
    (ht : ‖component M (J x)‖ ≤ B*r^2) (i j : Axis) :
    ‖M i j - component M x * coord x i * coord x j‖ ≤ 4*B*r+B*r^2 := by
  obtain ⟨h₁,h₂⟩ := four_tests (nonneg_form hm x (J x)) hr hc
    ((Complex.re_le_norm _).trans ht)
  have hb (z : ℂ) (u v : V) (hu : Orientation.sq u = 1) (hv : Orientation.sq v = 1) :
      ‖z * coord u i * coord v j‖ ≤ ‖z‖ := by
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (by positivity) (coord_small hv _)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (coord_small hu _))
  rw [frame_identity hx M i j,add_sub_cancel_left]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((hb _ _ _ hx (unit_J hx)).trans h₁)
    ((hb _ _ _ (unit_J hx) hx).trans h₂)))
    ((hb _ _ _ (unit_J hx) (unit_J hx)).trans ht)).trans_eq
  ring

def length (k : V) := √(Orientation.sq k)
def direction (k : V) := (length k)⁻¹ • k
def coefficient (w β : ℝ) (k : V) := β*w*intensity w β k (realPol (direction k))
def frameConst (w β : ℝ) := 1/(β*w) + transConst w / β

variable {k : V} {w β : ℝ}

lemma length_pos (hk : k ≠ 0) : 0 < length k :=
  sqrt_pos.mpr (lt_of_le_of_ne (sq_nonneg' _) (Ne.symm (mt sq_eq_zero.mp hk)))

lemma length_sq (k : V) : length k ^ 2 = Orientation.sq k := sq_sqrt (sq_nonneg' k)

lemma direction_unit (hk : k ≠ 0) : Orientation.sq (direction k) = 1 := by
  have he : Orientation.sq (direction k) = (length k)⁻¹^2 * Orientation.sq k := by
    simp [direction,Orientation.sq,dot]; ring
  rw [he,← length_sq,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (length_pos hk).ne')]

lemma dir_orthogonal (k : V) : dot (J (direction k)) k = 0 := by
  simp [direction,dot,J]; ring

lemma unit_intensity (hw : 0 < w) (hb : 0 < β) (k : V) (e : V) (he : Orientation.sq e = 1) :
    intensity w β k (realPol e) ≤ 1/(β*w) := by
  have he' : ∑ i, ‖realPol e i‖^2 = 1 := by
    simpa [realPol,Fin.sum_univ_two,coord,Orientation.sq,dot,← pow_two] using he
  exact (intensity_bounds hw hb _ _).2.trans_eq (by rw [he'])

lemma coefficient_bounds (hw : 0 < w) (hb : 0 < β) (hk : k ≠ 0) :
    0 ≤ coefficient w β k ∧ coefficient w β k ≤ 1 := by
  have hh := unit_intensity hw hb k _ (direction_unit hk)
  rw [le_div_iff₀ (by positivity),mul_comm] at hh
  exact ⟨mul_nonneg (by positivity) (intensity_bounds hw hb _ _).1,hh⟩

lemma longitudinal_eq (k : V) (χ : ℝ) (i j : Axis) :
    longitudinal w β χ k i j =
      (χ / (β*w) : ℝ) * (coord (direction k) i : ℂ) * coord (direction k) j := by
  have hc (i : Axis) : coord (direction k) i = (length k)⁻¹ * coord k i := by
    simp [coord,direction]
  simp only [longitudinal,Matrix.of_apply,hc,← length_sq,div_eq_mul_inv,← inv_pow]
  push_cast; ring

theorem polarization_bound (hw : 0 < w) (hb : 0 < β) (hk : k ≠ 0) (i j : Axis) :
    ‖bulkSpectrum w β k i j - longitudinal w β (coefficient w β k) k i j‖ ≤
      4*frameConst w β * length k + frameConst w β * length k ^ 2 := by
  have hx := direction_unit hk
  have ht := transverse hw hb k _ (unit_J hx) (dir_orthogonal k)
  rw [longitudinal_eq,coefficient,mul_div_cancel_left₀ _ (mul_pos hb hw).ne',
    ← component_eq hw hb]
  apply frame_bound hx (bulk_bound hw hb k) (length_pos hk)
  · rw [component_eq hw hb,Complex.ofReal_re]
    exact (unit_intensity hw hb _ _ hx).trans (le_add_of_nonneg_right
      (div_nonneg (transConst_pos hw).le hb.le))
  · rw [length_sq,frameConst,add_mul]
    apply ht.trans
    rw [div_mul_eq_mul_div (transConst w)]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) (sq_nonneg' _))

end Melting.Fine

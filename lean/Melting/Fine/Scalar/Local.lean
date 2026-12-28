import Melting.Fine.Scalar.Differential
import Melting.Fine.Scalar.Linear
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Local rules on the energy coordinates. We keep the derivatives as
linear and bilinear forms until the sum over the supports is taken. -/
noncomputable section
open Real Finset
open scoped RealInnerProductSpace Classical
namespace Melting.Fine.Scalar

namespace Analytic.Tube
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : ℝ} {f : Rule E} (h : Tube f 3 M)

include h
lemma dd_add (x v w u : E) :
    D (D f (v+w)) u x 0 = D (D f v) u x 0 + D (D f w) u x 0 := by
  have hi (x : E) : D f (v+w) x 0 = D f v x 0 + D f w x 0 := h.add _ _ _ (by norm_num)
  have hh := ((h.derive v).hasD u x (y := 0) (by norm_num)).add
    ((h.derive w).hasD u x (y := 0) (by norm_num))
  have he := (h.derive (v+w)).hasD u x (y := 0) (by norm_num)
  simp_rw [hi] at he
  exact he.unique hh

lemma dd_smul (x v u : E) (c : ℝ) :
    D (D f (c • v)) u x 0 = c • D (D f v) u x 0 := by
  have hi (x : E) : D f (c • v) x 0 = c • D f v x 0 := h.hom _ _ (by norm_num) _
  have hh := ((h.derive v).hasD u x (y := 0) (by norm_num)).const_smul c
  have he := (h.derive (c • v)).hasD u x (y := 0) (by norm_num)
  simp_rw [hi] at he
  exact he.unique hh

def dd (x : E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun v := (h.derive v).derivative (by norm_num) x
  map_add' v w := by ext u; simp only [d_eq,LinearMap.add_apply,h.dd_add,Complex.add_re]
  map_smul' c v := by ext u; simp [d_eq,h.dd_smul]

end Analytic.Tube

abbrev Vec (ι : Type) := EuclideanSpace ℝ ι

variable {ι : Type} [Fintype ι]

def loc (S : Finset ι) (x : Vec ι) := √(∑ i ∈ S, x i ^ 2)

omit [Fintype ι] in
lemma loc_nn (S : Finset ι) (x : Vec ι) : 0 ≤ loc S x := sqrt_nonneg _
omit [Fintype ι] in
lemma loc_sq (S : Finset ι) (x : Vec ι) :
    loc S x ^ 2 = ∑ i ∈ S, x i ^ 2 := sq_sqrt (by positivity)
lemma loc_le (S : Finset ι) (x : Vec ι) : loc S x ≤ ‖x‖ := by
  apply (sq_le_sq₀ (loc_nn _ _) (norm_nonneg _)).mp
  rw [loc_sq,EuclideanSpace.real_norm_sq_eq]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

omit [Fintype ι] in
lemma loc_entry {S : Finset ι} {i : ι} (hi : i ∈ S) (x : Vec ι) : |x i| ≤ loc S x := by
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  exact single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) hi

structure LocalRule (ι : Type) [Fintype ι] where
  val : Vec ι → ℝ
  d : Vec ι → Vec ι →ₗ[ℝ] ℝ
  H : Vec ι → Vec ι →ₗ[ℝ] Vec ι →ₗ[ℝ] ℝ
  support : Finset ι
  weight : ℝ
  nn : 0 ≤ weight
  top : ∀ x, |val x| ≤ weight
  first : ∀ x v, |d x v| ≤ weight * loc support v
  lip : ∀ x y v, |d x v - d y v| ≤ weight * loc support v * loc support (x-y)
  second : ∀ x v u, |H x v u| ≤ weight * loc support v * loc support u
  hLip : ∀ x y v u, |H x v u-H y v u| ≤
    weight * loc support v * loc support u * loc support (x-y)
  taylor : ∀ x y, |val x-val y-d y (x-y)| ≤ weight * loc support (x-y)^2
  taylor₂ : ∀ x y v, |d x v-d y v-H y v (x-y)| ≤ weight * loc support v * loc support (x-y)^2

namespace LocalRule
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M c : ℝ} {f : Analytic.Rule E}

def ofTube (h : Analytic.Tube f 3 M) (S : Finset ι) (U : Vec ι →ₗ[ℝ] E)
    (hc : 1 ≤ c) (hu : ∀ v, ‖U v‖ ≤ c * loc S v) : LocalRule ι where
  val x := (f (U x) 0).re
  d x := (h.derivative (by norm_num) (U x)).comp U
  H x := LinearMap.mk₂ ℝ (fun v u => h.dd (U x) (U v) (U u))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  support := S
  weight := 1024*M*c^3
  nn := by have := h.nn; positivity
  top x := by
    apply ((Complex.abs_re_le_norm _).trans (h.bound _ _ (by norm_num))).trans
    have := h.nn
    exact (le_mul_of_one_le_right this (one_le_pow₀ hc (n := 3))).trans
      (by linarith only [mul_nonneg this (pow_nonneg (zero_le_one.trans hc) 3)])
  first x v := by
    apply (h.first (by norm_num) (U x) (U v)).trans
    have := h.nn
    apply (mul_le_mul_of_nonneg_left (hu v) (by positivity : 0 ≤ 4*M)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc (by decide : 1 ≤ 3)) this,
        mul_nonneg this (zero_le_one.trans hc)]) (loc_nn _ _)
  lip x y v := by
    have := h.nn
    simp only [LinearMap.comp_apply]
    apply (h.second (by norm_num) (U x) (U y) (U v)).trans
    rw [← map_sub]
    have hv := loc_nn S v
    have hy := loc_nn S (x-y)
    grw [hu (x-y),hu v]
    have hh : 208*M*c^2 ≤ 1024*M*c^3 := by
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc (by decide : 2 ≤ 3)) this,
        mul_nonneg this (sq_nonneg c)]
    linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg (loc_nn S v) (loc_nn S (x-y)))]
  second x v u := by
    have := h.nn
    apply (h.d_bound le_rfl (U v) (U x) (U u)).trans
    have hv := loc_nn S v
    have ht := loc_nn S u
    grw [hu u,hu v]
    have hh : 16*M*c^2 ≤ 1024*M*c^3 := by
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc (by decide : 2 ≤ 3)) this,
        mul_nonneg this (sq_nonneg c)]
    linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg (loc_nn S v) (loc_nn S u))]
  hLip x y v u := by
    have := h.nn
    change |h.dd (U x) (U v) (U u) - h.dd (U y) (U v) (U u)| ≤ _
    apply (h.d_lip le_rfl (U v) (U x) (U y) (U u)).trans
    rw [← map_sub]
    have hv := loc_nn S v
    have ht := loc_nn S u
    have hy := loc_nn S (x-y)
    grw [hu (x-y),hu u,hu v]
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg this
      (pow_nonneg (zero_le_one.trans hc) 3)) (loc_nn S v)) (loc_nn S u)) (loc_nn S (x-y))]
  taylor x y := by
    have := h.nn
    rw [LinearMap.comp_apply,map_sub]
    apply (h.expansion (by norm_num) (U x) (U y)).trans
    rw [← map_sub]
    grw [hu (x-y)]
    have hh : 48*M*c^2 ≤ 1024*M*c^3 := by
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc (by decide : 2 ≤ 3)) this,
        mul_nonneg this (sq_nonneg c)]
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (loc S (x-y)))]
  taylor₂ x y v := by
    have := h.nn
    change |h.derivative (by norm_num) (U x) (U v) - h.derivative (by norm_num) (U y) (U v) -
      h.dd (U y) (U v) (U (x-y))| ≤ _
    rw [map_sub]
    apply (h.d_expansion le_rfl (U v) (U x) (U y)).trans
    rw [← map_sub]
    have hv := loc_nn S v
    grw [hu (x-y),hu v]
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg this
      (pow_nonneg (zero_le_one.trans hc) 3)) (loc_nn S v)) (sq_nonneg (loc S (x-y)))]

end LocalRule
end Melting.Fine.Scalar

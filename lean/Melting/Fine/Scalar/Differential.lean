import Melting.Fine.Scalar.Tube

noncomputable section
open Real Filter Metric
open scoped Topology
namespace Melting.Fine.Scalar.Analytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a M : ℝ} {f : Rule E}
namespace Tube

lemma change (h : Tube f a M) (u v x : E) {y : E} (hy : ‖y‖+1 ≤ a) :
    Tendsto (fun t : ℝ => t⁻¹ • (f (x+t • u+t • v) y - f (x+t • u) y) -
      D f v (x+t • u) y) (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := hi.const_mul (48*M*‖v‖^2)
  rw [mul_zero] at hh
  apply squeeze_zero_norm' _ hh
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← dist_eq_norm_sub]
  exact h.quotient _ _ hy ht

lemma slope (h : Tube f a M) (v x : E) {y : E} (hy : ‖y‖+1 ≤ a) :
    Tendsto (fun t : ℝ => t⁻¹ • (f (x+t • v) y - f x y)) (𝓝[>] 0) (𝓝 (D f v x y)) := by
  simpa only [zero_add,zero_smul,add_zero] using (h.hasD v x hy).tendsto_slope_zero_right

lemma add (h : Tube f a M) (u v x : E) {y : E} (hy : ‖y‖+2 ≤ a) :
    D f (u+v) x y = D f u x y + D f v x y := by
  have hy' : ‖y‖+1 ≤ a := by linarith
  have hd : Tendsto (fun t : ℝ => D f v (x+t • u) y) (𝓝[>] 0) (𝓝 (D f v x y)) := by
    simpa using (((h.derive v).hasD u x (y := y) (by linarith)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  have he := (h.slope u x hy').add ((h.change u v x hy').add hd)
  rw [zero_add] at he
  apply tendsto_nhds_unique (h.slope _ _ hy')
  apply he.congr
  intro t
  rw [sub_add_cancel,← smul_add,add_comm (f _ y - f _ y),sub_add_sub_cancel,smul_add,add_assoc]

def derivative (h : Tube f a M) (ha : 2 ≤ a) (x : E) : E →ₗ[ℝ] ℝ where
  toFun v := (D f v x 0).re
  map_add' u v := by rw [h.add _ _ _ (by simpa),Complex.add_re]
  map_smul' c v := by
    rw [h.hom _ _ (by simp; linarith)]
    simp

lemma d_eq (h : Tube f a M) (ha : 2 ≤ a) (x v : E) :
    h.derivative ha x v = (D f v x 0).re := rfl

lemma lip (h : Tube f a M) (ha : 1 ≤ a) (x y : E) :
    ‖f x 0 - f y 0‖ ≤ 52*M*‖x-y‖ := by
  have hz : ‖(0:E)‖+1 ≤ a := by simpa
  have hm := h.nn
  by_cases hd : ‖x-y‖ ≤ 1
  · have ht := h.taylor (x-y) y hz 1
    rw [one_smul,add_sub_cancel,one_smul,one_pow,mul_one] at ht
    have hh := norm_le_norm_sub_add (f x 0-f y 0) (D f (x-y) y 0)
    have hb := h.D_bound (x-y) y hz
    linarith only [ht,hh,hb,mul_le_mul_of_nonneg_left
      (show ‖x-y‖^2 ≤ ‖x-y‖ by nlinarith [norm_nonneg (x-y)]) hm]
  apply (norm_sub_le _ _).trans
  linarith only [h.bound x 0 (by linarith),h.bound y 0 (by linarith),hm,
    mul_le_mul_of_nonneg_left (le_of_not_ge hd) hm]

lemma first (h : Tube f a M) (ha : 2 ≤ a) (x v : E) :
    |h.derivative ha x v| ≤ 4*M*‖v‖ :=
  (Complex.abs_re_le_norm _).trans (h.D_bound _ _ (by simp; linarith))

lemma second (h : Tube f a M) (ha : 2 ≤ a) (x y v : E) :
    |h.derivative ha x v - h.derivative ha y v| ≤ 208*M*‖v‖*‖x-y‖ := by
  rw [d_eq,d_eq,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (((h.derive v).lip (by linarith) x y).trans_eq (by ring))

lemma expansion (h : Tube f a M) (ha : 2 ≤ a) (x y : E) :
    |(f x 0).re - (f y 0).re - h.derivative ha y (x-y)| ≤ 48*M*‖x-y‖^2 := by
  have ht := h.taylor (x-y) y (y := 0) (by simp; linarith) 1
  rw [one_smul,add_sub_cancel,one_smul,one_pow,mul_one] at ht
  rw [d_eq,← Complex.sub_re,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans ht

lemma d_bound (h : Tube f a M) (ha : 3 ≤ a) (v x u : E) :
    |(h.derive v).derivative (by linarith) x u| ≤ 16*M*‖v‖*‖u‖ :=
  ((h.derive v).first (by linarith) _ _).trans_eq (by ring)

lemma d_lip (h : Tube f a M) (ha : 3 ≤ a) (v x y u : E) :
    |(h.derive v).derivative (by linarith) x u -
      (h.derive v).derivative (by linarith) y u| ≤ 832*M*‖v‖*‖u‖*‖x-y‖ :=
  ((h.derive v).second (by linarith) _ _ _).trans_eq (by ring)

lemma d_expansion (h : Tube f a M) (ha : 3 ≤ a) (v x y : E) :
    |h.derivative (by linarith) x v - h.derivative (by linarith) y v -
      (h.derive v).derivative (by linarith) y (x-y)| ≤ 192*M*‖v‖*‖x-y‖^2 :=
  ((h.derive v).expansion (by linarith) x y).trans_eq (by ring)

end Tube
end Melting.Fine.Scalar.Analytic

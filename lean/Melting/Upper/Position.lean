import Melting.Upper.Smoothed

/-! Pointwise exponential position suppression for (smooth), prior to
integration in Y. All constants are uniform in the volume and the source. -/
noncomputable section
open Orientation MeasureTheory Real Finset Melting.Tree
namespace Melting.Upper
open scoped Classical

variable {κ K t C : ℝ} {n m : ℕ} (hk : 1 ≤ κ) (hu : κ ≤ K)

theorem position_residual (H : Parameters K t C n) (X : Edge → V) (x : ↥(hex m))
    (hx : x.val = 0) {v : V} (hv : Wave v) :
    let Z := residualIntegral (hex m) hk hu n t X (fun _ => 1)
    0 < Z.re ∧
    ‖residualIntegral (hex m) hk hu n t X (positionFactor v x)‖ ≤
      (1/8)*exp (-7*m)*Z.re := by
  let w := fun p : Part (hex m) => labelWeight (hex m) hk hu n t X p.val
  let u := fun p : Part (hex m) => labelInsertion hk hu n t (liftArray X) x v p.val
  have hw (p : Part (hex m)) : |w p| ≤ (polymers (hex m)).bound p :=
    (label_bounds hk hu H (part_mem p).1 X x v).1
  have hv' (p : Part (hex m)) : ‖u p‖ ≤ (polymers (hex m)).bound p :=
    (label_bounds hk hu H (part_mem p).1 X x v).2
  dsimp only
  rw [residual_partition hk hu H,Complex.ofReal_re,residual_source hk hu H _ _ hv]
  refine ⟨(Polymer.deletion hw site_nonempty univ (small _)).1,
    source_component hw site_nonempty (small _) x.val u hv' m ?_⟩
  intro i hi hne
  have hs := (mem_filter.mp hi).2
  rw [hx] at hs
  have hr := bonds_rooted (part_mem i).2 0 hs
  have hp := (part_mem i).1
  have h := source_length hv x (label_periodic hk hu n t _ hp) hr
    (label_supported hk hu n t _ hp) hne
  exact_mod_cast h

include hk hu in
theorem position_smoothed (H : Parameters K t C n) (Y : Field m) (x : ↥(hex m))
    (hx : x.val = 0) {v : V} (hv : Wave v) :
    let Z := smoothed (hex m) κ t n Y (fun _ => 1)
    0 < Z.re ∧ ‖smoothed (hex m) κ t n Y (positionFactor v x)‖ ≤
      (1/8)*exp (-7*m)*Z.re := by
  obtain ⟨X,r,hr,h⟩ := smooth_factor hk hu H Y
  obtain ⟨hp,hb⟩ := position_residual hk hu H X x hx hv
  simp only [h,Complex.re_ofReal_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  exact ⟨mul_pos hr hp,by rw [mul_left_comm _ r]; exact mul_le_mul_of_nonneg_left hb hr.le⟩

lemma zero_in_hex (hm : 0 < m) : (0:T) ∈ hex m := by simp [hex_mem,hm]

def SmoothedPosition (m : ℕ) (κ t : ℝ) (n : ℕ) (v : V) (G : ℝ) :=
  ∃ (x : ↥(hex m)) (μ : Measure (Field m)), x.val = 0 ∧
    let Z := fun Y => (smoothed (hex m) κ t n Y (fun _ => 1)).re
    Integrable Z μ ∧ 0 < (∫ Y, Z Y ∂μ) ∧
    G = (∫ Y, (smoothed (hex m) κ t n Y (positionFactor v x)).re ∂μ) / (∫ Y, Z Y ∂μ)

include hk hu in
theorem of_smoothed_position (H : Parameters K t C n) {v : V} (hv : Wave v) {G : ℝ}
    (h : SmoothedPosition m κ t n v G) : G ≤ (1/8)*exp (-7*m) := by
  obtain ⟨x,μ,hx,hi,hp,rfl⟩ := h
  rw [div_le_iff₀ hp,← integral_const_mul]
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  apply Filter.Eventually.of_forall
  intro Y
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (position_smoothed hk hu H Y x hx hv).2

end Melting.Upper

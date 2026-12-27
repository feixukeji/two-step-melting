import Melting.Upper.Joint
import Melting.Upper.Reduction

/-! The exponential bound after the triangular block comparison. -/
noncomputable section
open Orientation Real MeasureTheory
namespace Melting.Upper
open Gaussian

variable {K₀ K C t : ℝ} {L m : ℕ}
variable (hk : 1 ≤ 1+K) (hu : 1+K ≤ K₀)
include hk hu

theorem marginal_position (H : Parameters K₀ t C (L^2)) (hm : 0 < m) {v : V} (hv : Wave v) :
    let Λ := hex m
    (∫ p, Gaussian.density (1+K) (L^2) (gamma t) p *
      cos (dot v (u (fill Λ 0 p) 0)) ∂reference Λ) ≤
      (1/8)*exp (-7*m) * ∫ p, Gaussian.density (1+K) (L^2) (gamma t) p ∂reference Λ := by
  let Λ := hex m
  let x : ↥Λ := ⟨0,zero_in_hex hm⟩
  let χ := positionFactor v x
  let J := fun (Z : BondArray Λ) (p : Sample Λ) => (joint (1+K) t (L^2) Z p : ℂ)*χ p.2
  let B := (1/8)*exp (-7*(m:ℝ))
  have hc : Measurable χ := by unfold χ positionFactor phase dot cart; fun_prop
  have hi : Integrable (Function.uncurry J) (volume.prod (reference Λ)) :=
    joint_inserted hk H.ht _ hc (fun _ => (phase_norm _).le)
  have he : ∀ᵐ Z : BondArray Λ, ‖∫ p, J Z p ∂reference Λ‖ ≤ B * marginal (1+K) t (L^2) Z := by
    filter_upwards [hi.prod_right_ae,marginal_eq hk H.ht (L^2) Λ] with Z hZ hz
    have h' := congrArg Complex.re hz
    simp only [Complex.ofReal_re,Complex.re_ofReal_mul] at h'
    unfold J
    rw [integral_joint_inserted _ _ _ _ χ hZ,h',norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (exp_pos _),mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (position_smoothed hk hu H _ x rfl hv).2 (exp_nonneg _)
  have h := norm_integral_le_of_norm_le ((marginal_integrable Λ hk H.ht (L^2)).const_mul B) he
  rw [integral_const_mul,marginal_mass Λ hk H.ht,integral_integral_swap hi] at h
  have h1 := (Complex.re_le_norm _).trans h
  have hf (p : Sample Λ) :
      (∫ Z, J Z p) = (normalization Λ t:ℂ) *
        ((Gaussian.density (1+K) (L^2) (gamma t) p:ℂ)*χ p.2) := by
    unfold J
    rw [integral_mul_const,integral_complex_ofReal,joint_integral H.ht,Complex.ofReal_mul,mul_assoc]
  have h2 : (∫ p, (∫ Z, J Z p) ∂reference Λ).re =
      ∫ p, (∫ Z, J Z p).re ∂reference Λ := (integral_re hi.integral_prod_right).symm
  have hχ (p : Sample Λ) : (χ p.2).re = cos (dot v (u (fill Λ 0 p) 0)) := by
    have h0 : (fill Λ 0 p).1 0 = p.2 x := by simp [fill,Λ,zero_in_hex hm,x]
    rw [u,h0]
    exact phase_re _
  rw [h2] at h1
  simp_rw [hf,Complex.re_ofReal_mul,hχ,integral_const_mul (normalization Λ t)] at h1
  rw [mul_left_comm B] at h1
  exact le_of_mul_le_mul_left h1 (normalization_pos Λ H.ht)

/-- No further assumptions on the coarse integral. The parameters are
chosen once for the whole interval of costs and all wave vectors. -/
theorem coarse_position (H : Parameters K₀ t C (L^2)) (hm : 0 < m) {v : V} (hv : Wave v) :
    cPos L m (gamma t) K v ≤ (1/8)*exp (-7*m) := by
  rw [cPos,coarse,coarse_eq,div_le_iff₀ (density_mass _ hk H.hn (gamma_pos H.ht))]
  exact marginal_position hk hu H hm hv

end Melting.Upper

namespace Melting
open Upper

theorem position_of_comparison {K₀ K β δ C t : ℝ} {L : ℕ}
    (h : Parameters (1+K₀) t C (L^2)) (hL : 0 < L)
    (hk : 0 < K) (hu : K ≤ K₀) (hb : 0 < β) (hd : Valid δ)
    (hcomp : ∀ Λ x y, Bulk δ Λ x y → ∀ m, m = side L δ (radius x y) → 2 ≤ m →
      ∀ v, Wave v → Gv₀ (K/β) β v Λ x y ≤ cPos L m (Gaussian.gamma t) K v)
    (v : V) (hv : Wave v) : ExpUpper (Bulk δ) (Gv₀ (K/β) β v) := by
  refine transfer_exp (m₀ := 2) hL hd.1
    (fun Λ x y => gibbs_bounded (div_pos hk hb) hb Λ (position v x y)
      (fun _ => abs_cos_le_one _)) (by norm_num : (0:ℝ) < 1/8)
      (by norm_num : (0:ℝ) < 7) ?_
  intro Λ x y hxy m he hm
  exact (hcomp Λ x y hxy m he hm v hv).trans
    (coarse_position (by linarith : 1 ≤ 1+K) (by linarith : 1+K ≤ 1+K₀) h (by omega) hv)

end Melting

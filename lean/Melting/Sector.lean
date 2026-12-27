import Melting.Blocks
import Orientation.Joint.Results

noncomputable section
open Orientation Real
open scoped ENNReal
namespace Melting

variable {w : ℝ} {F : Corr} {D : Scope}

theorem power_of_bounds (hl : PowLower D F) (hu : PowUpper D F) : Power D F := by
  obtain ⟨c,t,hc,ht,h⟩ := hl
  obtain ⟨C,a,hC,ha,h'⟩ := hu
  refine ⟨c,C,a,max a t,hc,hC,ha,le_max_left _ _,fun Λ x y hxy => ⟨?_,h' Λ x y hxy⟩⟩
  have hr : 0 ≤ radius x y := sqrt_nonneg _
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by linarith : 1 ≤ 2 + radius x y) (neg_le_neg (le_max_right a t))) hc.le).trans (h Λ x y hxy)

lemma admissible_quadratic (hw : 0 < w) : admissibleCore w (quadratic w) := by
  refine ⟨hw,by simp [quadratic],?_,fun _ => le_rfl⟩
  intro x
  have hn : lat (-x) = -lat x := by simpa using lat_sub 0 x
  simp [quadratic,hn,Orientation.sq,dot]

/-- In zero disclination gauge the old quadratic-core theorem supplies the
low-temperature estimates, including every fixed real frequency. -/
theorem solid_zero (hw : 0 < w) : Solid₀ w := by
  obtain ⟨T₀,C,c,hT,hC,hc,K,hK,h⟩ := Orientation.finite_volume
  have hq := admissible_quadratic hw
  let l := min 1 w
  let M := T₀ * l⁻¹ * log (2/l)
  intro α
  refine ⟨max 1 (max M (4 * α^2 * C)),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro β hb δ hd
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hb
  obtain ⟨hβ,hα⟩ := max_lt_iff.mp h₂
  have hbp := zero_lt_one.trans h₁
  have hv := h w (quadratic w) hq β hβ.le
  constructor
  · intro Λ x y hxy
    have ho := (hv Λ hxy.1.1).2.2.1
    have hdif := diff_moment (Λ := Λ) hq hbp (Controlled.rotation x) (Controlled.rotation y)
    have hd' : gibbs Λ (quadratic w) β (fun z => (omega x z - omega y z)^2) ≤ 4 * (C / β) :=
      by linarith only [hdif,(ho x y).1,(ho y x).1]
    refine le_trans ?_ (gibbs_cosine_lower (Λ := Λ) hq hbp
      ((Controlled.rotation x).sub (Controlled.rotation y)) α)
    have ha : 4 * α^2 * (C/β) < 1 := by rw [← mul_div_assoc]; exact (div_lt_one hbp).mpr hα
    linarith only [ha,mul_le_mul_of_nonneg_left hd' (show 0 ≤ α^2 / 2 by positivity)]
  · intro v hv'
    have hs : 0 < Orientation.sq v := lt_of_le_of_ne (sq_nonneg' v)
      (fun he => hv'.2 (sq_eq_zero.mp he.symm))
    apply power_of_bounds
    · refine ⟨1,C * Orientation.sq v / β,one_pos,by positivity,?_⟩
      intro Λ x y hxy
      rw [one_mul,← neg_div,← neg_mul]
      exact ((hv Λ hxy.1.1).2.2.2.2.2.1 v hv'.1 hv'.2 x y hxy.2.1).1
    · refine ⟨K δ v,c * Orientation.sq v / β,hK δ v,by positivity,?_⟩
      intro Λ x y hxy
      rw [← neg_div,← neg_mul]
      exact ((hv Λ hxy.1.1).2.2.2.2.2.1 v hv'.1 hv'.2 x y hxy.2.1).2 δ hd.1
        (.inl hxy.2.2.1)

theorem fixedK_of_upper (hu : U) (hl : PathLower) : FixedK₀ := by
  intro K₀ hK
  obtain ⟨b₀,hb,h⟩ := hu K₀ hK
  refine ⟨b₀,hb,?_⟩
  intro K hk hkk β hβ hβ' δ hd
  obtain ⟨h₁,h₂⟩ := h K hk hkk β hβ hβ' δ hd
  exact ⟨fun α ha => power_of_bounds (hl _ _ (div_pos hk hβ) hβ δ hd α ha) (h₂ α ha),h₁⟩

theorem fixedCost_of_fixedK (h : FixedK₀) : FixedCost₀ := by
  intro w hw
  obtain ⟨b₀,hb,hu⟩ := h 1 one_pos
  refine ⟨solid_zero hw,min (1/w) b₀,by positivity,?_⟩
  intro β hβ hm
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hm
  have he := hu (β*w) (mul_pos hβ hw) ((lt_div_iff₀ hw).mp h₁).le β hβ h₂.le
  rwa [mul_div_cancel_left₀ _ hβ.ne'] at he

end Melting

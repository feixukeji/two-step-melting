import Melting.Fine.Scalar.Feedback

/-! Pair the sine and cosine experiments before passing to the limit.
Their squared weights sum to one at every cell, also for the random
part of the response. -/
noncomputable section
open Orientation Real Filter Finset
open scoped Topology RealInnerProductSpace Classical
namespace Melting.Fine.Scalar
variable {F G : Family} {p q : ℝ → ℝ} {w β r L : ℝ}

lemma mix_pair (F G : Family) (s : Point) :
    mix (act (wave (pulse sin)) F) (act (wave (pulse sin)) G) s +
    mix (act (wave (pulse cos)) F) (act (wave (pulse cos)) G) s = mix F G s := by
  have hh (q : ℝ → ℝ) (F : Family) :
      avg (act (wave (pulse q)) F s) = mult (pulse q s) s.2.1 (avg (F s)) :=
    (avg_map _ (F s)).symm
  simp only [mix,hh,← add_div]
  apply congrArg (· / denom s.2.1)
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,mult_apply,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [pulse,profileAt]
  linear_combination (avg (F s) i * avg (G s) i) *
    sin_sq_add_cos_sq (dot s.1 (lat i.1))

lemma mix_const (s : Point) (hs : Orientation.sq (ray s) = 1) :
    mix (repeatFace ray) (repeatFace ray) s = 1 := by
  unfold mix repeatFace
  rw [avg_const,face_inner,show dot (ray s) (ray s) = 1 from hs,mul_one,div_self (denom_pos _).ne']

lemma plane_bounded (ht : Tone p q) : Bounded (plane q ray) :=
  (face_simple ray_unit).bounded.act ht.slow.contract

lemma mix_scale (a : ℝ) (F G : Family) (s : Point) :
    mix (a • F) (a • G) s = a^2 * mix F G s := by
  rw [mix,Pi.smul_apply,Pi.smul_apply]
  change ⟪avg (fun ω => a • F s ω),avg (fun ω => a • G s ω)⟫ / _ = _
  rw [avg_smul,avg_smul,real_inner_smul_left,real_inner_smul_right,mix]
  ring

lemma small_product {f g : Point → ℝ} (hf : Tendsto f bulk (𝓝 0))
    (hg : ∀ᶠ s in bulk, |g s| ≤ 2) :
    Tendsto (fun s => f s*g s) bulk (𝓝 0) := by
  have hh := hf.abs.mul_const 2
  rw [abs_zero,zero_mul] at hh
  apply squeeze_zero_norm' _ hh
  filter_upwards [hg] with s hs
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)

namespace Gas.Warm
variable (h : Warm w β r L)

def energy (F : Family) (s : Point) := mix F F s + mix (h.response F) F s
def applied (q : ℝ → ℝ) := act h.p.projection (signal w β q ray)
def reading (s : Point) := (h.energy (h.applied sin) s + h.energy (h.applied cos) s) /
    strength w β ^ 2

lemma response_bounded (hf : Bounded F) : Bounded (h.response F) := by
  obtain ⟨B,hb,hh⟩ := hf
  exact ⟨B,hb,hh.mono fun s hs => (h.response_rms F s).trans hs⟩

lemma energy_change (he : Near F G) (hb : Bounded G) :
    Tendsto (fun s => h.energy F s - h.energy G s) bulk (𝓝 0) := by
  have ht := (mix_change he he hb hb).add
    (mix_change (h.response_near he) he (h.response_bounded hb) hb)
  rw [zero_add] at ht
  simpa only [energy,add_sub_add_comm] using ht

lemma energy_scale (c : ℝ) (F : Family) (s : Point) :
    h.energy (c • F) s = c^2 * h.energy F s := by
  have he : h.response (c • F) = c • h.response F := h.response_times (fun _ => c) F
  rw [energy,he,mix_scale,mix_scale,energy,mul_add]

lemma reading_change :
    Tendsto (fun s => h.reading s - (h.energy (plane sin ray) s + h.energy (plane cos ray) s))
      bulk (𝓝 0) := by
  have ht := ((h.energy_change (h.projected_signal sine)
    ((plane_bounded sine).smul _)).add (h.energy_change (h.projected_signal cosine)
    ((plane_bounded cosine).smul _))).div_const (strength w β ^ 2)
  rw [zero_add,zero_div] at ht
  apply ht.congr
  intro s
  rw [h.energy_scale,h.energy_scale,reading,applied,applied]
  have := strength_pos h.p.hw h.p.hb
  field_simp
  ring

lemma modulated_mix (ht : Tone p q) :
    Tendsto (fun s => h.inverseGain s * mix (h.response (plane q ray)) (plane q ray) s -
      mix (act (wave (pulse q)) h.correct) (plane q ray) s) bulk (𝓝 0) := by
  simpa only [mix_times] using mix_change (h.modulate ht) (Near.refl (plane q ray))
    (h.correct_regular.bounded.act ht.slow.contract) (plane_bounded ht)

theorem inverse_reading : Tendsto (fun s => h.reading s*h.inverseGain s) bulk (𝓝 1) := by
  have ht := ((small_product h.reading_change h.inverse_bound).add
    ((h.modulated_mix sine).add (h.modulated_mix cosine))).add_const 1
  norm_num only [zero_add] at ht
  apply ht.congr'
  filter_upwards [ray_unit] with s hs
  have h₁ : mix (plane sin ray) (plane sin ray) s + mix (plane cos ray) (plane cos ray) s = 1 :=
    (mix_pair _ _ _).trans (mix_const _ hs)
  have h₂ : mix (act (wave (pulse sin)) h.correct) (plane sin ray) s +
      mix (act (wave (pulse cos)) h.correct) (plane cos ray) s = h.gain s := by
    rw [plane,plane,mix_pair]
    unfold mix repeatFace
    rw [avg_const]; rfl
  simp only [energy,inverseGain]
  linear_combination (h.gain s - 1) * h₁ - h₂

end Gas.Warm
end Melting.Fine.Scalar

import Melting.Fine.Direction

/-! An oscillation test for the finite-volume waves. An approximating
constant only needs to work for all sufficiently large boxes at each fixed
frequency; the size of the box may depend on the frequency. -/
noncomputable section
open Orientation Real Filter
open scoped Topology
namespace Melting.Fine.Scalar

variable {w β : ℝ}

def sample (w β : ℝ) (k : V) (n : ℕ) :=
  β*w*(power w β k (realPol (direction k)) (box 0 n) / (box 0 n).card)

theorem sample_limit (hw : 0 < w) (hb : 0 < β) (k : V) :
    Tendsto (sample w β k) atTop (𝓝 (coefficient w β k)) :=
  (intensity_limit hw hb k _ 0).const_mul _

lemma near_bound {n : ℕ} {a d : ℝ}
    (h : ∀ v ∈ nearValues w β n, |v-a| ≤ d) :
    upperValue w β n - lowerValue w β n ≤ 2*d := by
  have hs : upperValue w β n ≤ a+d :=
    csSup_le (near_nonempty _ _ _) fun v hv => by linarith only [(abs_le.mp (h v hv)).2]
  have hi : a-d ≤ lowerValue w β n :=
    le_csInf (near_nonempty _ _ _) fun v hv => by linarith only [(abs_le.mp (h v hv)).1]
  linarith only [hs,hi]

lemma vanish_of_local (hw : 0 < w) (hb : 0 < β)
    (h : ∀ ε : ℝ, 0 < ε → ∃ a : ℝ,
      ∀ᶠ k in 𝓝[≠] (0 : V), |coefficient w β k - a| ≤ ε) :
    VanishingOscillation w β := by
  rw [VanishingOscillation,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨a,ha⟩ := h (ε/4) (by positivity)
  obtain ⟨δ,hδ,hk⟩ := Metric.mem_nhdsWithin_iff.mp ha
  have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_lt_const hδ] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sub_nonneg.mpr (envelopes hw hb n).2.1)]
  apply lt_of_le_of_lt (near_bound (a := a) (d := ε/4) _) (by linarith)
  rintro _ ⟨k,h₀,h₁,rfl⟩
  exact hk ⟨Metric.mem_ball.mpr (by simpa using h₁.trans_lt hn),h₀⟩

theorem oscillation_iff (hw : 0 < w) (hb : 0 < β) :
    VanishingOscillation w β ↔ ∃ χ : ℝ, Tendsto (coefficient w β) (𝓝[≠] 0) (𝓝 χ) := by
  refine ⟨fun h => ⟨_,scalar_limit hw hb h⟩,?_⟩
  rintro ⟨χ,hχ⟩
  apply vanish_of_local hw hb
  intro ε hε
  refine ⟨χ,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hχ ε hε] with k hk
  exact (Real.dist_eq _ _ ▸ hk : |coefficient w β k - χ| < ε).le

theorem vanish_of_boxes (hw : 0 < w) (hb : 0 < β)
    (h : ∀ ε : ℝ, 0 < ε → ∃ a : ℝ,
      ∀ᶠ k in 𝓝[≠] (0 : V), ∀ᶠ n in atTop, |sample w β k n - a| ≤ ε) :
    VanishingOscillation w β := by
  apply vanish_of_local hw hb
  intro ε hε
  obtain ⟨a,ha⟩ := h ε hε
  refine ⟨a,?_⟩
  filter_upwards [ha] with k hk
  exact le_of_tendsto ((sample_limit hw hb k).sub_const a).abs hk

def traceValue (w β : ℝ) (k : V) := β*w*(intensity w β k (realPol (1,0)) +
  intensity w β k (realPol (0,1)))

lemma trace_frame (M : Mat) {e : V} (he : Orientation.sq e = 1) :
    component M (1,0) + component M (0,1) = component M e + component M (J e) := by
  have h : (e.1:ℂ)*e.1 + (e.2:ℂ)*e.2 = 1 := by
    exact_mod_cast (show e.1*e.1+e.2*e.2 = 1 from he)
  simp [component,Fin.sum_univ_two,coord,J]
  linear_combination -(M 0 0 + M 1 1) * h

lemma trace_eq (hw : 0 < w) (hb : 0 < β) {k : V} (hk : k ≠ 0) :
    traceValue w β k - coefficient w β k =
      β*w*intensity w β k (realPol (J (direction k))) := by
  have h := trace_frame (bulkSpectrum w β k) (direction_unit hk)
  simp_rw [component_eq hw hb,← Complex.ofReal_add,Complex.ofReal_inj] at h
  rw [traceValue,h,mul_add,coefficient,add_sub_cancel_left]

lemma trace_error (hw : 0 < w) (hb : 0 < β) :
    Tendsto (fun k => traceValue w β k - coefficient w β k) (𝓝[≠] 0) (𝓝 0) := by
  have h := ((length_limit.pow 2).const_mul (transConst w) |>.div_const β).const_mul (β*w)
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_div] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [self_mem_nhdsWithin] with k hk
  have ht := transverse hw hb k _ (unit_J (direction_unit hk)) (dir_orthogonal k)
  rw [component_eq hw hb,Complex.norm_real] at ht
  rw [trace_eq hw hb hk,norm_mul,Real.norm_eq_abs (β*w),abs_of_pos (mul_pos hb hw),length_sq]
  exact mul_le_mul_of_nonneg_left ht (mul_pos hb hw).le

theorem trace_iff (hw : 0 < w) (hb : 0 < β) :
    VanishingOscillation w β ↔ ∃ χ : ℝ, Tendsto (traceValue w β) (𝓝[≠] 0) (𝓝 χ) := by
  rw [oscillation_iff hw hb]
  constructor
  · rintro ⟨χ,h⟩
    exact ⟨χ,by simpa only [sub_add_cancel,zero_add] using (trace_error hw hb).add h⟩
  · rintro ⟨χ,h⟩
    exact ⟨χ,by simpa only [sub_sub_cancel,sub_zero] using h.sub (trace_error hw hb)⟩

end Melting.Fine.Scalar

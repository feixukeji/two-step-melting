import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Analytic dependence for a contraction on a ball. We use the same
one-variable statement for tilt parameters and simultaneous recentering. -/
noncomputable section
open Metric Filter
open scoped NNReal Topology
namespace Melting.Upper

variable {E : Type} [NormedAddCommGroup E]
  {r : ℝ} {f : E → E}

structure Contracts (r : ℝ) (f : E → E) : Prop where
  rad : 0 ≤ r
  start : ‖f 0‖ ≤ r / 2
  step : ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖f u - f v‖ ≤ 1/2 * ‖u-v‖

namespace Contracts

lemma maps (h : Contracts r f) : Set.MapsTo f (closedBall 0 r) (closedBall 0 r) := by
  intro u hu
  rw [mem_closedBall,dist_zero_right] at hu ⊢
  have h1 := h.step u 0 hu (by simpa using h.rad)
  rw [sub_zero] at h1
  linarith [norm_le_norm_sub_add (f u) (f 0), h.start]

lemma exists_solution [CompleteSpace E] (h : Contracts r f) : ∃ u, ‖u‖ ≤ r ∧ f u = u := by
  have hf : ContractingWith (1/2 : ℝ≥0) (h.maps.restrict f _ _) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    change dist (f u) (f v) ≤ _ * dist (u:E) (v:E)
    rw [dist_eq_norm,dist_eq_norm]
    push_cast
    exact h.step u v (by simpa only [mem_closedBall,dist_zero_right] using u.prop) (by simpa only [mem_closedBall,dist_zero_right] using v.prop)
  obtain ⟨u,hu,he,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    h.maps hf (mem_closedBall_self h.rad) (edist_ne_top _ _)
  exact ⟨u,by simpa using hu,he⟩

lemma unique (h : Contracts r f) {u v : E} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r)
    (h₁ : f u = u) (h₂ : f v = v) : u = v := by
  have he := h.step u v hu hv
  rw [h₁,h₂] at he
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

lemma bound (h : Contracts r f) {u : E} (hu : ‖u‖ ≤ r) (he : f u = u) :
    ‖u‖ ≤ 2*‖f 0‖ := by
  have h1 := h.step u 0 hu (by simpa using h.rad)
  rw [sub_zero,he] at h1
  linarith [norm_le_norm_sub_add u (f 0)]

lemma iterate_norm (h : Contracts r f) (n : ℕ) : ‖f^[n] 0‖ ≤ r := by
  simpa using (h.maps.iterate n) (mem_closedBall_self h.rad)

lemma iterate_error (h : Contracts r f) {u : E} (hu : ‖u‖ ≤ r) (he : f u = u) (n : ℕ) :
    dist u (f^[n] 0) ≤ (1/2:ℝ)^n*r := by
  rw [dist_eq_norm]
  induction n with
  | zero => simpa
  | succ n ih =>
    have hh := h.step u _ hu (h.iterate_norm n)
    rw [he] at hh
    rw [Function.iterate_succ_apply',pow_succ]
    linarith

theorem holomorphic [NormedSpace ℂ E] [CompleteSpace E] {s : Set ℂ} {F : ℂ → E → E} {u : ℂ → E} (hs : IsOpen s)
    (h : ∀ z ∈ s, Contracts r (F z))
    (hf : ∀ v : ℂ → E, DifferentiableOn ℂ v s → (∀ z ∈ s, ‖v z‖ ≤ r) →
      DifferentiableOn ℂ (fun z => F z (v z)) s)
    (hu : ∀ z ∈ s, ‖u z‖ ≤ r ∧ F z (u z) = u z) : DifferentiableOn ℂ u s := by
  have hd (n : ℕ) : DifferentiableOn ℂ (fun z => (F z)^[n] 0) s := by
    induction n with
    | zero => exact differentiableOn_const _
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact hf _ ih fun z hz => (h z hz).iterate_norm n
  have ht : TendstoUniformlyOn (fun n z => (F z)^[n] 0) u atTop s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have he := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const r
    rw [zero_mul] at he
    filter_upwards [he.eventually_lt_const hε] with n hn z hz
    exact ((h z hz).iterate_error (hu z hz).1 (hu z hz).2 n).trans_lt hn
  exact ht.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hd) hs

end Contracts
end Melting.Upper

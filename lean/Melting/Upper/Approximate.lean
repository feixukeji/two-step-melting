import Melting.Upper.SumLog

/-! Analytic translates of a common real approximation. Bounds uniform
in Y allow measurability to be recovered from the real trace. -/
noncomputable section
open Orientation Real MeasureTheory Metric Finset
namespace Melting.Upper.Twist
open Gaussian

variable {m n : ℕ} {κ K t C : ℝ} (hk : 1 ≤ κ) (hu : κ ≤ K) (H : Parameters K t C n)
  {Y U : Field m} {g : GaugeChoice m}

def trace (hk : 1 ≤ κ) (hu : κ ≤ K) (H : Parameters K t C n) (Y : Field m) :=
  let p := basePoint hk hu H Y
  scalar hk hu t n (liftArray p.u) * Complex.exp (initialLog hk hu n t (layers m) p.X)

lemma trace_error (hm : Large m) (Y : Field m) :
    ‖(Wreal κ t n Y:ℂ) - trace hk hu H Y‖ ≤ (m:ℝ)^(-(10:ℝ)) * Wreal κ t n Y := by
  let p := basePoint hk hu H Y
  obtain ⟨he,hp⟩ := p.factor H
  rw [he,Complex.ofReal_mul,hp]
  change ‖_ - scalar hk hu t n (liftArray p.u)*_‖ ≤ _
  rw [← mul_sub,norm_mul,mul_left_comm ((m:ℝ)^(-(10:ℝ)))]
  exact mul_le_mul_of_nonneg_left (residual_error hk hu H hm p.X) (norm_nonneg _)

def cap (m : ℕ) (K t : ℝ) := (exp (volumeCost m) * peak t ^ (edges (hex m)).card) *
    exp (scalarCost K t * (4*(Fintype.card (FaceSet m):ℝ))) * exp (layers m * volumeCost m)

lemma cap_pos (m : ℕ) (K : ℝ) {t : ℝ} (ht : 0 < t) : 0 < cap m K t := by
  have h := peak_pos ht
  unfold cap; positivity

def V (hk : 1 ≤ κ) (hu : κ ≤ K) (H : Parameters K t C n)
    (U : Field m) (g : GaugeChoice m) (h : Admissible U g) (z : ℂ) (Y : Field m) :=
  let T := (trajectory_exists H hk hu Y h.half).some
  scalar hk hu t n (T.q z) * Complex.exp (T.Vlog H g z)

lemma V_holo (h : Admissible U g) (Y : Field m) :
    DifferentiableOn ℂ (fun z => V hk hu H U g h z Y) disk := by
  let T := (trajectory_exists H hk hu Y h.half).some
  exact T.scalar_holomorphic.mul (T.Vlog_holo H h).cexp

lemma V_real (h : Admissible U g) (Y : Field m) (r : ℝ) (hr : (r:ℂ) ∈ disk) :
    V hk hu H U g h r Y = trace hk hu H (r • U + Y) := by
  let T := (trajectory_exists H hk hu Y h.half).some
  change scalar hk hu t n (T.q r) * Complex.exp (T.Vlog H g r) = _
  rw [T.Vlog_real H g _ hr,(T.real_value H _ hr).1]
  rfl

lemma V_zero (h : Admissible U g) (Y : Field m) :
    V hk hu H U g h 0 Y = trace hk hu H Y := by
  simpa using V_real hk hu H h Y 0 (by simpa using zero_disk)

lemma V_bound (h : Admissible U g) (Y : Field m) {z : ℂ} (hz : z ∈ disk) :
    ‖V hk hu H U g h z Y‖ ≤ cap m K t := by
  let T := (trajectory_exists H hk hu Y h.half).some
  have hl : l2 (drive U) ≤ Fintype.card (FaceSet m) := by
    have hh (i : FaceSet m) (_ : i ∈ univ) : ‖drive U i‖^2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm _ i).trans (by linarith [h.small]))
    simpa [l2] using sum_le_card_nsmul _ _ 1 hh
  have hs := scalarCost_pos K H.ht
  have hp := peak_pos H.ht
  change ‖scalar hk hu t n (T.q z) * Complex.exp (T.Vlog H g z)‖ ≤ _
  rw [norm_mul,Complex.norm_exp,cap]
  apply mul_le_mul _ (exp_monotone ((Complex.re_le_norm _).trans (T.Vlog_bounded H h hz)))
    (by positivity) (by positivity)
  apply (T.scalar_uniform H h.half hz).trans
  gcongr

lemma tiny (m : ℕ) : ∃ R : ℝ, 0 < R ∧ ∀ U : Field m, ‖U‖ ≤ R →
    Admissible U (fun _ _ => 0) := by
  have h0 : D (0:Field m) = 0 := map_zero (damping (hex m))
  have hc := (continuous_D (Λ := hex m)).continuousAt (x := 0)
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc (1/48) (by norm_num)
  refine ⟨δ/2,by positivity,fun U hu => ?_⟩
  have hh := hd (x := U) (by rw [dist_zero_right]; linarith)
  rw [h0,dist_zero_right] at hh
  constructor
  · apply (inc_bound _ (by norm_num : (0:ℝ) ≤ 3) (rows m).row (raw U)).trans
    rw [raw,lift_norm_eq]; linarith
  · intro _ _ _ e _
    have hz : link (0 : Disp (hex m)) e = 0 := by simp [link,zeroExtend]
    rw [diff,hz,sub_zero]
    exact (norm_le_pi_norm _ _).trans (by linarith)

lemma trace_cont (m : ℕ) : Continuous (trace hk hu H (m := m)) := by
  obtain ⟨R,hR,hr⟩ := tiny m
  apply trace_continuous _ (M := cap m K t) hR
  intro Y U hu'
  let h := hr U hu'
  exact ⟨fun z => V hk hu H _ _ h z Y,V_holo hk hu H h Y,
    fun _ hz => V_bound hk hu H h Y hz,fun r hr => V_real hk hu H h Y r hr⟩

theorem V_meas (h : Admissible U g) (z : ℂ) (hz : z ∈ disk) :
    AEStronglyMeasurable (V hk hu H U g h z) volume := by
  apply trace_meas (V_holo hk hu H h) _ z hz
  intro r hr
  have he : V hk hu H U g h r = fun Y => trace hk hu H (r • U + Y) :=
    funext fun Y => V_real hk hu H h Y _ hr
  rw [he]
  exact ((trace_cont hk hu H m).comp (continuous_const.add continuous_id)).measurable.aestronglyMeasurable

end Melting.Upper.Twist

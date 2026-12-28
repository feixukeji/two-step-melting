import Melting.Fine.Scalar.Power

/-! Recover the true Fourier intensity. The normalization uses the
number of padded cells in the control problem and the number of sites
in the original finite-box power. -/
noncomputable section
open Orientation Real Filter
open scoped Topology RealInnerProductSpace Classical
namespace Melting.Fine.Scalar
variable {w β r L : ℝ}

lemma power_pair (hw : 0 < w) (hb : 0 < β) (Λ : Region) (k e : V) :
    power w β k (realPol e) Λ =
      moment Λ w β (planeTest sin k e) + moment Λ w β (planeTest cos k e) := by
  have hr : polField k (realPol e) Complex.re = planeTest cos k e := by
    funext f; ext <;>
      simp [polField,realPol,coord,planeTest,phaseAt,Orientation.wave,Upper.phase_re,mul_comm]
  have hi : polField k (realPol e) Complex.im = planeTest sin k e := by
    funext f; ext <;>
      simp [polField,realPol,coord,planeTest,phaseAt,Orientation.wave,Upper.phase_im,mul_comm]
  rw [power,Fine.avg,gibbs_amp _ _ _ (admissible_quadratic hw) hb,hr,hi,add_comm]
  rfl

def ratio (n : ℕ) := (((n:ℝ)+1)/(n+2:ℝ))^2
lemma ratio_limit : Tendsto ratio atTop (𝓝 1) := by
  have hh := ((tendsto_natCast_div_add_atTop (1:ℝ)).comp (tendsto_add_atTop_nat 1)).pow 2
  rw [one_pow] at hh
  apply hh.congr
  intro n
  simp [ratio,add_assoc,show (1:ℝ)+1 = 2 by norm_num]

namespace Gas.Warm
variable (h : Warm w β r L)

lemma applied_avg (q : ℝ → ℝ) (k : V) (n m : ℕ) :
    avg (h.applied q (k,n,m)) = h.p.V₀ n (planeTest q k (direction k)) :=
  avg_const (I := Path n m) (h.p.V₀ n (planeTest q k (direction k)))

lemma applied_energy (q : ℝ → ℝ) (k : V) (n m : ℕ) :
    let v := h.p.V₀ n (planeTest q k (direction k))
    h.energy (h.applied q) (k,n,m) =
      (‖v‖^2 + ⟪avg (h.tangent n m v),v⟫) / denom n := by
  intro v
  rw [energy,mix,mix,response,applied_avg,real_inner_self_eq_norm_sq,add_div]

lemma time_limit (k : V) (n : ℕ) :
    Tendsto (fun m => h.reading (k,n,m)) atTop (𝓝 (sample w β k n*Scalar.ratio n)) := by
  have hs := h.actual_limit n (planeTest sin k (direction k))
  have hc := h.actual_limit n (planeTest cos k (direction k))
  have ht := ((hs.div_const (denom n)).add (hc.div_const (denom n))).div_const
    (strength w β^2)
  simp only [reading,applied_energy]
  apply ht.trans
  have hw := h.p.hw
  have hb := h.p.hb
  rw [sample,Scalar.ratio,power_pair hw hb,box_size,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    denom_eq,strength,sq_sqrt (by positivity)]
  apply le_of_eq
  congr 1
  field_simp

lemma difference :
    Tendsto (fun s => Fine.coefficient w β s.1-h.reading s) bulk (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  rw [often]
  filter_upwards with k
  have hn := (sample_limit h.p.hw h.p.hb k).mul ratio_limit
  rw [mul_one] at hn
  filter_upwards [Metric.tendsto_nhds.mp hn _ (half_pos he)] with n h₁
  filter_upwards [Metric.tendsto_nhds.mp (h.time_limit k n) _ (half_pos he)] with m h₂
  rw [Real.dist_eq,sub_zero,← Real.dist_eq,dist_comm]
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add h₂ h₁).trans_eq (add_halves _))

theorem coefficient_inverse :
    Tendsto (fun s => Fine.coefficient w β s.1 * h.inverseGain s) bulk (𝓝 1) := by
  have ht := (small_product h.difference h.inverse_bound).add h.inverse_reading
  rw [zero_add] at ht
  exact ht.congr fun _ => by ring

end Gas.Warm
end Melting.Fine.Scalar

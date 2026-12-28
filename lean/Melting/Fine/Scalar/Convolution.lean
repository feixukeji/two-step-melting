import Melting.Fine.Scalar.Trajectory
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt

/-! The finite-step recursion converges to the Gaussian convolution for
trigonometric polynomials. The time mesh can depend on the finite spatial
dimension throughout. -/
noncomputable section
open Real Finset Filter
open scoped RealInnerProductSpace Topology
namespace Melting.Fine.Scalar

def mesh (n : ℕ) := (√(n:ℝ))⁻¹
lemma mesh_nn (n : ℕ) : 0 ≤ mesh n := by unfold mesh; positivity
lemma mesh_time {n : ℕ} (hn : 0 < n) : (n:ℝ)*(mesh n)^2 = 1 := by
  rw [mesh,inv_pow,sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]
lemma mesh_limit : Tendsto mesh atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

lemma mesh_cos (c : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)*(cos (mesh n*c)-1)) atTop (𝓝 (-(c*c)/2)) := by
  have h := ((mesh_limit.pow 2).mul_const (c^4 * (5/96)))
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ h
  have hl := (mesh_limit.mul_const c).abs
  rw [zero_mul,abs_zero] at hl
  filter_upwards [hl.eventually_lt_const one_pos,eventually_gt_atTop 0] with n hn hn'
  have he := mesh_time hn'
  have ht := mul_le_mul_of_nonneg_left (cos_bound hn.le) (Nat.cast_nonneg (α := ℝ) n)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at ht
  rw [← abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
    show |mesh n*c|^4 = (mesh n*c)^4 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs,pow_mul]] at ht
  rw [Real.norm_eq_abs]
  convert ht using 1
  · congr 1; linear_combination -(c^2/2)*he
  · linear_combination -(mesh n^2 * c^4 * (5/96))*he

variable {I E : Type} [Fintype I] [Nonempty I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Nonempty I] in
lemma avg_limit {f : ℕ → I → ℝ} {g : I → ℝ} (h : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (g i))) :
    Tendsto (fun n => avg (f n)) atTop (𝓝 (avg g)) := by
  simp only [avg,smul_eq_mul]
  exact (tendsto_finsetSum univ fun i _ => h i).const_mul _

namespace Noise
variable (N : Noise I E)

def Symmetric := ∃ e : I ≃ I, ∀ i, N.ξ (e i) = - N.ξ i
def symbol (r : ℝ) (u : E) := avg fun i => cos (r*⟪u,N.ξ i⟫)

lemma symbol_limit (u : E) :
    Tendsto (fun n => N.symbol (mesh n) u ^ n) atTop (𝓝 (exp (-⟪u,N.T u⟫/2))) := by
  have hh := avg_limit (I := I) (fun i => mesh_cos ⟪u,N.ξ i⟫)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*(N.symbol (mesh n) u-1)) atTop
      (𝓝 (-⟪u,N.T u⟫/2)) := by
    have he (x : ℝ) : -(x*x)/2 = (-1/2)*(x*x) := by ring
    simp_rw [he] at hh
    simp only [avg_mul,avg_sub,avg_const,N.second] at hh
    rwa [show -⟪u,N.T u⟫/2 = (-1/2)*⟪u,N.T u⟫ by ring]
  simpa only [add_sub_cancel] using
    tendsto_one_add_pow_exp_of_tendsto (g := fun n => N.symbol (mesh n) u-1) ht

omit [Nonempty I] in
lemma walk_cos (h : N.Symmetric) (r : ℝ) (u x : E) :
    N.walk r (fun y => cos ⟪u,y⟫) x = cos ⟪u,x⟫ * N.symbol r u := by
  obtain ⟨e,he⟩ := h
  have hz : avg (fun i => sin (r*⟪u,N.ξ i⟫)) = 0 := by
    have hh := avg_equiv e (fun i => sin (r*⟪u,N.ξ i⟫))
    simp only [he,inner_neg_right,mul_neg,sin_neg,avg,sum_neg_distrib,smul_neg] at hh
    exact neg_eq_self.mp hh
  simp only [walk,inner_add_right,real_inner_smul_right,cos_add,avg_sub,avg_mul,hz,
    mul_zero,sub_zero,symbol]

variable {J : Type}
def polynomial (S : Finset J) (c : J → ℝ) (u : J → E) (x : E) :=
  ∑ j ∈ S, c j * cos ⟪u j,x⟫

omit [Nonempty I] in
lemma walk_poly (h : N.Symmetric) (S : Finset J) (c : J → ℝ) (u : J → E) (r : ℝ) (n : ℕ) :
    (N.walk r)^[n] (polynomial S c u) =
      polynomial S (fun j => c j * N.symbol r (u j)^n) u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    funext x
    unfold walk polynomial
    rw [avg_sum]
    apply sum_congr rfl
    intro j _
    dsimp only
    rw [avg_mul,show avg (fun i => cos ⟪u j,x+r • N.ξ i⟫) = _ from N.walk_cos h r (u j) x,pow_succ]
    ring

def smooth (S : Finset J) (c : J → ℝ) (u : J → E) :=
  polynomial S (fun j => c j * exp (-⟪u j,N.T (u j)⟫/2)) u

theorem poly_limit (h : N.Symmetric) (S : Finset J) (c : J → ℝ) (u : J → E) (x : E) :
    Tendsto (fun n => (N.walk (mesh n))^[n] (polynomial S c u) x) atTop
      (𝓝 (N.smooth S c u x)) := by
  simp_rw [walk_poly N h]
  exact tendsto_finsetSum S fun j _ => ((N.symbol_limit (u j)).const_mul _).mul_const _

variable [CompleteSpace E] {B : ℝ} {F : Jet E}

theorem convergence (h : Regular B 0 F) (hξ : ∀ i, ‖N.ξ i‖ ≤ B) (x : E) {a : ℝ}
    (ha : Tendsto (fun n => (N.walk (mesh n))^[n] (exp ∘ F.val) x) atTop (𝓝 a)) :
    Tendsto (fun n => exp ((N.steps B (mesh n) F n).val x)) atTop (𝓝 a) := by
  have ht := mesh_limit.const_mul (remainder B)
  have hu := mesh_limit.const_mul (2*errConst B)
  rw [mul_zero] at ht hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using ha.sub ht :
    Tendsto (fun n => (N.walk (mesh n))^[n] (exp ∘ F.val) x - remainder B * mesh n) atTop (𝓝 a))
    (by simpa using ha.add ht :
    Tendsto (fun n => (N.walk (mesh n))^[n] (exp ∘ F.val) x + remainder B * mesh n) atTop (𝓝 a))
  all_goals
    filter_upwards [hu.eventually_lt_const one_pos,mesh_limit.eventually_lt_const one_pos,
      eventually_gt_atTop 0] with n hn hs hp
    have hh := N.error h (mesh_nn n) hs.le hξ hn.le (mesh_time hp).le x
    rw [show (n:ℝ) * (remainder B * mesh n^3) = remainder B * mesh n by
      linear_combination remainder B * mesh n * mesh_time hp,abs_le] at hh
    linarith only [hh]

end Noise
end Melting.Fine.Scalar

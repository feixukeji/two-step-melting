import Melting.Fine.Scalar.Signs
import Mathlib.Analysis.Normed.Group.Tannery

/-! Walk limit on the range of the energy embedding. Off the range,
the choice of the smooth extension is immaterial. -/
noncomputable section
open Real Finset Filter
open scoped RealInnerProductSpace Topology Classical
namespace Melting.Fine.Scalar

variable {E I J : Type} [Fintype I] [Nonempty I] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

omit [Nonempty I] in
lemma avg_hasSum {f : I → J → ℝ} {s : I → ℝ} (h : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun j => avg (fun i => f i j)) (avg s) := by
  simp only [avg,smul_eq_mul]
  exact (hasSum_sum (s := univ) (fun i _ => h i)).mul_left _

namespace Noise
variable (N : Noise I E)

lemma symbol_bound (r : ℝ) (u : E) : |N.symbol r u| ≤ 1 :=
  abs_avg_le fun _ => abs_cos_le_one _

omit [Nonempty I] in
lemma series_walk (h : N.Symmetric) (r : ℝ) (d : J → ℝ) (u : J → E)
    (hd : Summable d) (x : E) (n : ℕ) :
    HasSum (fun j => d j * N.symbol r (u j)^n * cos ⟪u j,x⟫)
      ((N.walk r)^[n] (fun y => ∑' j, d j * cos ⟪u j,y⟫) x) := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero,mul_one,Function.iterate_zero_apply]
    exact (Summable.of_norm_bounded hd.norm fun j => by
      rw [norm_mul,Real.norm_eq_abs (cos _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)).hasSum
  | succ n ih =>
    have he := avg_hasSum (fun i => ih (x + r • N.ξ i))
    rw [Function.iterate_succ_apply']
    have hh (j) : avg (fun i => d j * N.symbol r (u j)^n * cos ⟪u j,x+r • N.ξ i⟫) =
        d j * N.symbol r (u j)^(n+1) * cos ⟪u j,x⟫ := by
      rw [avg_mul,show avg (fun i => cos ⟪u j,x+r • N.ξ i⟫) = _ from N.walk_cos h r (u j) x,
        pow_succ]; ring
    simp_rw [hh] at he
    exact he

theorem series_limit (h : N.Symmetric) (d : J → ℝ) (u : J → E)
    (hd : Summable d) (x : E) :
    Tendsto (fun n => (N.walk (mesh n))^[n] (fun y => ∑' j, d j*cos ⟪u j,y⟫) x) atTop
      (𝓝 (∑' j, d j * exp (-⟪u j,N.T (u j)⟫/2) * cos ⟪u j,x⟫)) := by
  simp_rw [fun n => (N.series_walk h (mesh n) d u hd x n).tsum_eq.symm]
  apply tendsto_tsum_of_dominated_convergence hd.norm
  · exact fun j => ((N.symbol_limit (u j)).const_mul _).mul_const _
  · filter_upwards with n j
    rw [norm_mul,norm_mul,Real.norm_eq_abs (cos _),norm_pow,Real.norm_eq_abs (N.symbol _ _)]
    exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) (N.symbol_bound _ _)))

end Noise

namespace Frame
variable {ι X : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] {P Q : QuadraticForm ℝ X}
  (A : Frame P Q E) (b : OrthonormalBasis ι ℝ E)

lemma walk_range {f g : E → ℝ} (h : ∀ x, f (A.K x) = g (A.K x)) (r : ℝ) (n : ℕ) (x : X) :
    ((A.noise b).walk r)^[n] f (A.K x) = ((A.noise b).walk r)^[n] g (A.K x) := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Noise.walk,Noise.walk]
    congr 1
    funext i
    obtain ⟨v,hv⟩ := A.noise_range b i
    rw [← hv,← map_smul,← map_add,ih]

theorem shift_limit {d : J → ℝ} (hd : Summable d) {F : J → X →ₗ[ℝ] ℝ}
    {g : E → ℝ} (hg : ∀ x, g (A.K x) = waves d F x) (x : X) :
    Tendsto (fun n => ((A.noise b).walk (mesh n))^[n] g (A.K x)) atTop
      (𝓝 (waves (fun j => d j * damping A.pos A.pos' (F j)) F x)) := by
  let u := fun j => A.repr (F j)
  let f := fun y => ∑' j, d j*cos ⟪u j,y⟫
  have h (y) : g (A.K y) = f (A.K y) := by simp [hg,f,u,waves,repr_eq]
  simp_rw [A.walk_range b h]
  have ht := (A.noise b).series_limit (A.noise_symm b) d u hd (A.K x)
  have he (j) : damping A.pos A.pos' (F j) = exp (-⟪u j,(A.noise b).T (u j)⟫/2) :=
    A.damp_eq _ _ (A.repr_eq _)
  unfold waves
  simp_rw [he]
  simpa only [f,u,repr_eq] using ht

end Frame
end Melting.Fine.Scalar

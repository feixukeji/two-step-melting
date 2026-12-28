import Melting.Fine.Scalar.Linear
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Recovery of the second derivative from the finite noise recursions.
Pointwise convergence is differentiated twice using uniform Taylor
remainders. Constants in these two passages can depend on the box. -/
noncomputable section
open Real Filter
open scoped Topology RealInnerProductSpace
namespace Melting.Fine.Scalar

lemma slope_limit {f : ℝ → ℝ} {x a C : ℝ} (ha : HasDerivAt f a x)
    {fₙ : ℕ → ℝ → ℝ} {b : ℕ → ℝ}
    (hc : ∀ y, Tendsto (fun n => fₙ n y) atTop (𝓝 (f y)))
    (ht : ∀ᶠ n in atTop, ∀ t : ℝ, |fₙ n (x+t) - fₙ n x - t*b n| ≤ C*t^2) :
    Tendsto b atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hl := ha.tendsto_slope_zero_right
  have hz : Tendsto (fun t : ℝ => C*t) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hi.const_mul C
  have he : 0 < ε/3 := by positivity
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,⟨ht₀,ht₁⟩,ht₂⟩ :=
    ((hpos.and (hz.eventually_lt_const he)).and
      (Metric.tendsto_nhds.mp hl _ he)).exists
  have hp : 0 < t := ht₀
  have hq := ((hc (x+t)).sub (hc x)).const_mul t⁻¹
  filter_upwards [ht,Metric.tendsto_nhds.mp hq _ he] with n hn hs
  have hd : |t⁻¹*(fₙ n (x+t)-fₙ n x) - b n| ≤ C*t := by
    rw [show t⁻¹*(fₙ n (x+t)-fₙ n x) - b n = (fₙ n (x+t)-fₙ n x - t*b n)/t by field_simp,
      abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact (hn t).trans_eq (by ring)
  rw [smul_eq_mul,Real.dist_eq,abs_lt] at ht₂
  rw [Real.dist_eq,abs_lt] at hs ⊢
  rw [abs_le] at hd
  constructor <;> linarith

namespace Noise
variable {I E : Type} [Fintype I] [Nonempty I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {F : Jet E} {U : E → E →ₗ[ℝ] E} {C B : ℝ} {n : ℕ} (N : Noise I E)

def scoreAt (B : ℝ) (F : Jet E) (v : E) (n : ℕ) (s : ℝ) :=
  ⟪(N.steps B (mesh n) F n).grad (s • v),v⟫

lemma score_limit (h : Regular B 0 F) (hξ : ∀ i, ‖N.ξ i‖ ≤ B) (v : E) {p : ℝ → ℝ}
    (hp : ∀ s, Tendsto (fun n => (N.walk (mesh n))^[n] (exp ∘ F.val) (s • v)) atTop
      (𝓝 (exp (p s)))) {s a : ℝ} (ha : HasDerivAt p a s) :
    Tendsto (fun n => N.scoreAt B F v n s) atTop (𝓝 a) := by
  apply slope_limit (fₙ := fun n s => (N.steps B (mesh n) F n).val (s • v))
    (C := exp 4*‖v‖^2) ha
  · intro y
    simpa only [log_exp] using (N.convergence h hξ _ (hp y)).log (exp_pos _).ne'
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro t
  have hh := (N.steps_regular h (mesh_time hn).le).taylor ((s+t) • v) (s • v)
  rw [show (s+t) • v - s • v = t • v by rw [add_smul,add_sub_cancel_left],
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mesh_time hn,mul_one] at hh
  exact hh.trans_eq (by ring)

lemma linear_error [NeZero n] (h : Regular B 0 F) (hu : Hessian F U C)
    (v : E) (Y Z : History n I → E)
    (hy : N.Solves (mesh n) F 0 Y)
    (he : (N.steps B (mesh n) F n).grad 0 = avg (F.grad ∘ Y))
    (hz : N.act U Y v Z = Z) (s : ℝ) :
    |N.scoreAt B F v n s - N.scoreAt B F v n 0 - s*⟪avg Z,v⟫| ≤
      (8*C*‖v‖^3)*s^2 := by
  obtain ⟨X,hX,hx⟩ := N.terminal h (mesh_time (NeZero.pos n)) (s • v)
  have h₁ := (avg_pi_le _).trans (N.fields_error h hu hx hy Z hz)
  have h₂ : avg (F.grad ∘ X - F.grad ∘ Y - s • Z) =
      avg (F.grad ∘ X) - avg (F.grad ∘ Y) - s • avg Z := by
    change avg (fun i => (F.grad ∘ X) i - (F.grad ∘ Y) i - s • Z i) = _
    rw [avg_sub,avg_sub,avg_smul]
  rw [h₂] at h₁
  rw [scoreAt,scoreAt,hX,zero_smul,he,← real_inner_smul_left,← inner_sub_left,← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right h₁
    (norm_nonneg v)).trans_eq (by ring))

def Response (N : Noise I E) (F : Jet E) (U : E → E →ₗ[ℝ] E) (v : E)
    (n : ℕ) (Y Z : History n I → E) :=
  N.Solves (mesh n) F 0 Y ∧ N.act U Y v Z = Z

theorem response_limit (h : Regular B 0 F) (hu : Hessian F U C)
    (hξ : ∀ i, ‖N.ξ i‖ ≤ B) (v : E) {p p' : ℝ → ℝ} {a : ℝ}
    (hp : ∀ s, Tendsto (fun n => (N.walk (mesh n))^[n] (exp ∘ F.val) (s • v)) atTop
      (𝓝 (exp (p s)))) (hp' : ∀ s, HasDerivAt p (p' s) s) (ha : HasDerivAt p' a 0) :
    ∃ Y Z : ∀ n, History n I → E, (∀ n, 0 < n → N.Response F U v n (Y n) (Z n)) ∧
      Tendsto (fun n => ⟪avg (Z n),v⟫) atTop (𝓝 a) := by
  have hex (n : ℕ) : ∃ Y Z : History n I → E, 0 < n →
      N.Response F U v n Y Z ∧ (N.steps B (mesh n) F n).grad 0 = avg (F.grad ∘ Y) := by
    by_cases hn : 0 < n
    · let _ : NeZero n := ⟨hn.ne'⟩
      obtain ⟨Y,he,hy⟩ := N.terminal h (mesh_time hn) 0
      have hc := N.act_contract hu Y v
      exact ⟨Y,_,fun _ => ⟨⟨hy,hc.fixedPoint_isFixedPt⟩,he⟩⟩
    · exact ⟨0,0,fun h => (hn h).elim⟩
  choose Y Z hYZ using hex
  refine ⟨Y,Z,fun n hn => (hYZ n hn).1,?_⟩
  apply slope_limit (fₙ := N.scoreAt B F v) (C := 8*C*‖v‖^3) ha
    (fun s => N.score_limit h hξ v hp (hp' s))
  filter_upwards [eventually_gt_atTop 0] with n hn
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨⟨hy,hz⟩,he⟩ := hYZ n hn
  intro s
  rw [zero_add]
  exact N.linear_error h hu v _ _ hy he hz s

end Noise
end Melting.Fine.Scalar

import Melting.Fine.Scalar.Convolution
import Mathlib.Analysis.Normed.Group.Constructions

/-! Linearization of the terminal fixed point. In the history norm
the contraction factor is independent of the time mesh. -/
noncomputable section
open Real Filter
open scoped RealInnerProductSpace Topology NNReal
namespace Melting.Fine.Scalar

variable {I E : Type} [Fintype I] [Nonempty I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Jet E} {U : E → E →ₗ[ℝ] E} {C B r : ℝ} {n : ℕ}

structure Hessian (F : Jet E) (U : E → E →ₗ[ℝ] E) (C : ℝ) : Prop where
  nn : 0 ≤ C
  small : ∀ x v, 4*‖U x v‖ ≤ ‖v‖
  error : ∀ x y, ‖F.grad x-F.grad y-U y (x-y)‖ ≤ C*‖x-y‖^2

lemma predict_norm [NeZero n] (f : History n I → E) (ω) : ‖predict f ω‖ ≤ ‖f‖ :=
  norm_avg_le fun _ => norm_avg_le fun _ => norm_le_pi_norm _ _

omit [Nonempty I] in
lemma predict_smul (f : History n I → E) (ω) (s : ℝ) :
    predict (s • f) ω = s • predict f ω := by
  simp only [predict,past,Pi.smul_apply,avg_smul]

lemma avg_pi_le (f : I → E) : ‖avg f‖ ≤ ‖f‖ :=
  norm_avg_le fun _ => norm_le_pi_norm _ _

namespace Noise

variable (N : Noise I E) [NeZero n]
def act (U : E → E →ₗ[ℝ] E) (Y : History n I → E) (v : E) (Z : History n I → E) (ω) :=
  U (Y ω) (v + N.T (predict Z ω))

lemma predict_diff (f g : History n I → E) (ω) :
    ‖N.T (predict f ω) - N.T (predict g ω)‖ ≤ ‖f-g‖ := by
  rw [← map_sub,← show predict (f-g) ω = _ from congrFun (predict_sub f g) ω]
  exact (N.contraction _).trans (predict_norm _ _)

lemma act_lip (hu : Hessian F U C) (Y : History n I → E) (v : E) (Z W : History n I → E) :
    ‖N.act U Y v Z - N.act U Y v W‖ ≤ 1/4 * ‖Z-W‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro ω
  rw [Pi.sub_apply,act,act,← map_sub,add_sub_add_left_eq_sub]
  linarith only [(hu.small (Y ω) _).trans (N.predict_diff Z W ω)]

lemma act_contract (hu : Hessian F U C) (Y : History n I → E) (v : E) :
    ContractingWith (1/4:ℝ≥0) (N.act U Y v) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro Z W
  rw [dist_eq_norm,dist_eq_norm]
  push_cast
  exact N.act_lip hu Y v _ _

lemma act_norm (hu : Hessian F U C) (Y : History n I → E) (v : E)
    (Z : History n I → E) (hz : N.act U Y v Z = Z) : ‖Z‖ ≤ ‖v‖ := by
  have ht : ‖N.act U Y v Z‖ ≤ 1/4 * (‖v‖ + ‖Z‖) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro ω
    have hh := (hu.small (Y ω) (v+N.T (predict Z ω))).trans
      ((norm_add_le _ _).trans (add_le_add le_rfl ((N.contraction _).trans (predict_norm Z ω))))
    unfold act
    linarith only [hh]
  rw [hz] at ht
  linarith [norm_nonneg v]

lemma act_tail (hu : Hessian F U C) (Y : History n I → E) (v : E)
    (Z : History n I → E) (hz : N.act U Y v Z = Z) (m : ℕ) :
    ‖(N.act U Y v)^[m] 0 - Z‖ ≤ (1/4:ℝ)^m * ‖v‖ := by
  induction m with
  | zero => simpa using N.act_norm hu Y v Z hz
  | succ m ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    have hh := N.act_lip hu Y v ((N.act U Y v)^[m] 0) Z
    rw [hz] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

def Solves (r : ℝ) (F : Jet E) (x : E) (Y : History n I → E) :=
  ∀ ω, Y ω = x + N.raw r ω + N.T (predict (F.grad ∘ Y) ω)

lemma fields_lip (hf : Regular B 0 F) {x y : E} {X Y : History n I → E}
    (hx : N.Solves r F x X) (hy : N.Solves r F y Y) :
    ‖X-Y‖ ≤ 2*‖x-y‖ := by
  have h₁ : ‖F.grad ∘ X - F.grad ∘ Y‖ ≤ 1/4*‖X-Y‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro ω
    have he := norm_le_pi_norm (X-Y) ω
    rw [Pi.sub_apply] at he
    simp only [Pi.sub_apply,Function.comp_apply]
    linarith only [he,hf.lip (X ω) (Y ω)]
  have h₂ : ‖X-Y‖ ≤ ‖x-y‖ + 1/4*‖X-Y‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro ω
    rw [Pi.sub_apply,hx ω,hy ω,add_sub_add_comm,add_sub_add_right_eq_sub]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ((N.predict_diff _ _ ω).trans h₁))
  linarith [norm_nonneg (x-y)]

lemma fields_error (hf : Regular B 0 F) (hu : Hessian F U C)
    {v : E} {s : ℝ} {X Y : History n I → E}
    (hx : N.Solves r F (s • v) X) (hy : N.Solves r F 0 Y)
    (Z : History n I → E) (hz : N.act U Y v Z = Z) :
    ‖F.grad ∘ X - F.grad ∘ Y - s • Z‖ ≤ 8*C*(s^2 * ‖v‖^2) := by
  let d := F.grad ∘ X - F.grad ∘ Y - s • Z
  have hd := N.fields_lip hf hx hy
  rw [sub_zero,norm_smul,Real.norm_eq_abs] at hd
  have h : ‖d‖ ≤ C * (2*(|s| * ‖v‖))^2 + 1/4 * ‖d‖ := by
    have hc := hu.nn
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro ω
    have h₁ := (hu.error (X ω) (Y ω)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm (X-Y) ω).trans hd) 2) hu.nn)
    have h₂ : ‖U (Y ω) (N.T (predict d ω))‖ ≤ 1/4 * ‖d‖ := by
      linarith only [(hu.small (Y ω) _).trans ((N.contraction _).trans (predict_norm d ω))]
    have h₃ : X ω-Y ω = s • (v + N.T (predict Z ω)) + N.T (predict d ω) := by
      rw [hx ω,hy ω,zero_add]
      have hp (f g : History n I → E) : predict (f-g) ω = predict f ω - predict g ω :=
        congrFun (predict_sub f g) _
      simp only [d,hp,predict_smul,map_sub,map_smul,smul_add]
      abel
    have h₄ : d ω = (F.grad (X ω)-F.grad (Y ω)-U (Y ω) (X ω-Y ω)) +
        U (Y ω) (N.T (predict d ω)) := by
      rw [h₃,map_add,map_smul,show U (Y ω) (v + N.T (predict Z ω)) = Z ω from congrFun hz ω]
      simp only [d,Pi.sub_apply,Pi.smul_apply,Function.comp_apply]; abel
    rw [h₄]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  rw [mul_pow,mul_pow,sq_abs] at h
  change ‖d‖ ≤ _
  linarith only [h,norm_nonneg d]

end Noise
end Melting.Fine.Scalar

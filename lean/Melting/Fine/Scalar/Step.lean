import Melting.Fine.Scalar.Consistency

noncomputable section
open Real Finset
open scoped RealInnerProductSpace Classical
namespace Melting.Fine.Scalar.Noise

variable {I E : Type} [Fintype I] [Nonempty I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B t r : ℝ} {F : Jet E} (N : Noise I E)

lemma step_exp (h : Regular B t F) (hr : 0 ≤ r) (hs : r ≤ 1)
    (hξ : ∀ i, ‖N.ξ i‖ ≤ B) (hn : 2*errConst B*r ≤ 1)
    (x u : E) (hu : N.score r F x u = u) :
    |avg (fun i => exp (N.delta r F x u i)) - 1| ≤
      (((2*errConst B)^3 + 2*(errConst B)^2) + exp 4*B^2)*r^3 := by
  let d := N.delta r F x u
  have h₁ : |avg (fun i => exp (d i) - 1 - (d i + (r*⟪u,N.ξ i⟫)^2/2))| ≤
      ((2*errConst B)^3 + 2*(errConst B)^2)*r^3 := by
    apply abs_avg_le
    intro i
    obtain ⟨ha,hb⟩ := N.step_linear h hr hs hξ x u hu i
    exact exp_error hr hs (by unfold errConst; positivity) hn ha hb
  have he (i) : (r*⟪u,N.ξ i⟫)^2/2 = r^2/2*(⟪u,N.ξ i⟫ * ⟪u,N.ξ i⟫) := by ring
  simp_rw [he] at h₁
  rw [avg_sub,avg_sub,avg_const,avg_add,avg_mul,N.second] at h₁
  have h₂ : |avg d + r^2/2*⟪u,N.T u⟫| ≤ exp 4*B^2*r^3 :=
    (N.step_mean h _ _ hu).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr hs (by decide : 3 ≤ 4)) (by positivity))
  change |avg (fun i => exp (d i)) - 1| ≤ _
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def walk (r : ℝ) (g : E → ℝ) (x : E) := avg fun i => g (x + r • N.ξ i)

lemma local_error (h : Regular B t F) (hr : 0 ≤ r) (hs : r ≤ 1)
    (hξ : ∀ i, ‖N.ξ i‖ ≤ B) (hn : 2*errConst B*r ≤ 1)
    (x u : E) (hu : N.score r F x u = u) :
    |N.walk r (exp ∘ F.val) x - exp (N.bill r F x u)| ≤ remainder B * r^3 := by
  have he (i) : (exp ∘ F.val) (x+r • N.ξ i) =
      exp (N.bill r F x u) * exp (N.delta r F x u i) := by
    rw [← exp_add,delta,add_sub_cancel]; rfl
  have hh : N.bill r F x u ≤ B :=
    (sub_le_self _ (mul_nonneg (by positivity : 0 ≤ r^2/2) (N.variance u))).trans
      (avg_le fun _ => h.top _)
  unfold walk
  simp_rw [he]
  rw [avg_mul,← mul_sub_one,abs_mul,abs_of_pos (exp_pos _),remainder,mul_assoc]
  exact mul_le_mul (exp_le_exp.mpr hh) (N.step_exp h hr hs hξ hn x u hu) (abs_nonneg _) (exp_nonneg _)

lemma walk_dist {f g : E → ℝ} {C : ℝ} (h : ∀ x, |f x - g x| ≤ C) (r : ℝ) (x : E) :
    |N.walk r f x - N.walk r g x| ≤ C := by
  rw [walk,walk,← avg_sub]
  exact abs_avg_le fun _ => h _

variable [CompleteSpace E]

def steps (B r : ℝ) (F : Jet E) : ℕ → Jet E
  | 0 => F
  | n+1 =>
    let G := steps B r F n
    if h : Regular B (n*r^2) G ∧ r^2 ≤ 1 then N.advance h.1 h.2 else G

theorem steps_regular (h : Regular B 0 F) {n : ℕ} (hn : n*r^2 ≤ 1) :
    Regular B (n*r^2) (N.steps B r F n) := by
  induction n with
  | zero => simpa [steps] using h
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    have hp := ih (by linarith [sq_nonneg r])
    have hr : r^2 ≤ 1 := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg r)]
    rw [steps]
    rw [dite_eq_left ⟨hp,hr⟩,Nat.cast_succ,add_mul,one_mul]
    exact N.advance_regular hp hn

theorem error (h : Regular B 0 F) (hr : 0 ≤ r) (hs : r ≤ 1) (hξ : ∀ i, ‖N.ξ i‖ ≤ B)
    (hh : 2*errConst B*r ≤ 1) {n : ℕ} (hn : n*r^2 ≤ 1) (x : E) :
    |(N.walk r)^[n] (exp ∘ F.val) x - exp ((N.steps B r F n).val x)| ≤
      n * (remainder B * r^3) := by
  induction n generalizing x with
  | zero => simp [steps]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    have hn' : n*r^2 ≤ 1 := by linarith [sq_nonneg r]
    have hp := N.steps_regular h hn'
    have hr' : r^2 ≤ 1 := by nlinarith
    rw [steps]
    rw [dite_eq_left ⟨hp,hr'⟩,Nat.cast_succ,add_mul,one_mul,Function.iterate_succ_apply']
    apply (abs_sub_le _ (N.walk r (exp ∘ (N.steps B r F n).val) x) _).trans
    exact add_le_add (N.walk_dist (fun y => ih hn' y) r x)
      (N.local_error hp hr hs hξ hh x _ (N.advance_eq hp hr' _))

end Melting.Fine.Scalar.Noise

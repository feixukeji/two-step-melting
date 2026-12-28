import Melting.Fine.Scalar.History
import Melting.Fine.Scalar.Step

/-! Eliminate all intermediate scores. The terminal field solves a
single equation with a contraction uniform in the number of steps. -/
noncomputable section
open Finset
namespace Melting.Fine.Scalar.Noise

variable {I E : Type} [Fintype I] [Nonempty I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B r : ℝ} {F : Jet E} (N : Noise I E) {n : ℕ}

def raw (r : ℝ) (ω : History n I) := r • ∑ i, N.ξ (ω i)
def feedback (r : ℝ) (b : History n I → E) (ω : History n I) :=
  r^2 • N.T (∑ i, past i b ω)

omit [Nonempty I] in
lemma raw_push (r : ℝ) (i : I) (ω : History n I) :
    N.raw r (push i ω) = r • N.ξ i + N.raw r ω := by
  simp [raw,Fin.sum_univ_succ,push,smul_add]

lemma feedback_push (r : ℝ) (b : History (n+1) I → E) (i : I) (ω : History n I) :
    N.feedback r b (push i ω) = r^2 • N.T (avg b) +
      N.feedback r (fun y => b (push i y)) ω := by
  rw [feedback,Fin.sum_univ_succ,past_zero,map_add,smul_add]
  simp_rw [past_push]
  rfl

omit [Nonempty I] in
lemma feedback_eq (hr : (n:ℝ)*r^2 = 1) (b : History n I → E) (ω : History n I) :
    N.feedback r b ω = N.T (predict b ω) := by
  have hn : (n:ℝ) ≠ 0 := left_ne_zero_of_mul_eq_one hr
  have he : r^2 = (n:ℝ)⁻¹ := by field_simp; linarith only [hr]
  rw [feedback,he,predict,avg,Fintype.card_fin,map_smul]

variable [CompleteSpace E]

theorem paths (h : Regular B 0 F) (hn : (n:ℝ)*r^2 ≤ 1) (x : E) :
    ∃ Y : History n I → E,
      (N.steps B r F n).grad x = avg (F.grad ∘ Y) ∧
      ∀ ω, Y ω = x + N.raw r ω + N.feedback r (F.grad ∘ Y) ω := by
  induction n generalizing x with
  | zero =>
    refine ⟨fun _ => x,?_,?_⟩
    · simp [steps,Function.comp_def]
    · simp [feedback,raw]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    have hn' : n*r^2 ≤ 1 := by linarith [sq_nonneg r]
    have hr : r^2 ≤ 1 := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg r)]
    have hp := N.steps_regular h hn'
    let u := (N.advance hp hr).grad x
    choose Z hZ he using fun i => ih hn' (N.node r x u i)
    let Y : History (n+1) I → E := fun ω => Z (ω 0) (Fin.tail ω)
    have hy (i) (ω : History n I) : Y (push i ω) = Z i ω := by simp [Y,push]
    have ha : avg (F.grad ∘ Y) = u := by
      rw [avg_push]
      simp only [Function.comp_apply,hy]
      have hu : N.score r (N.steps B r F n) x u = u := N.advance_eq hp hr _
      unfold score at hu
      simp_rw [hZ] at hu
      exact hu
    refine ⟨Y,?_,?_⟩
    · rw [steps,dite_eq_left ⟨hp,hr⟩,ha]
    · intro ω
      obtain ⟨⟨i,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => I)).surjective ω
      change Y (push i y) = x + N.raw r (push i y) + N.feedback r (F.grad ∘ Y) (push i y)
      rw [hy,he,raw_push,feedback_push,ha]
      simp only [Function.comp_def,hy,node]
      abel

theorem terminal (h : Regular B 0 F) (hn : (n:ℝ)*r^2 = 1) (x : E) :
    ∃ Y : History n I → E,
      (N.steps B r F n).grad x = avg (F.grad ∘ Y) ∧
      ∀ ω, Y ω = x + N.raw r ω + N.T (predict (F.grad ∘ Y) ω) := by
  obtain ⟨Y,hy,he⟩ := N.paths h hn.le x
  exact ⟨Y,hy,fun ω => (he ω).trans (by rw [feedback_eq N hn])⟩

omit [CompleteSpace E] in
theorem contract [NeZero n] (h : Regular B 0 F)
    (Y Z : History n I → E) :
    avg (fun ω => ‖N.T (predict (F.grad ∘ Y) ω) - N.T (predict (F.grad ∘ Z) ω)‖^2) ≤
    (1/16:ℝ)*avg (fun ω => ‖Y ω - Z ω‖^2) := by
  let g := fun ω => F.grad (Y ω)-F.grad (Z ω)
  apply le_trans _ ((predict_l2 g).trans _)
  · apply avg_mono; intro ω
    rw [← map_sub,show predict (F.grad ∘ Y) ω - predict (F.grad ∘ Z) ω = predict g ω by
      rw [show g = fun i => F.grad (Y i) - F.grad (Z i) from rfl,predict_sub]; rfl]
    exact pow_le_pow_left₀ (norm_nonneg _) (N.contraction _) _
  · rw [← avg_mul]
    apply avg_mono; intro ω
    have hh := h.lip (Y ω) (Z ω)
    rw [sub_zero] at hh
    unfold g
    linarith only [pow_le_pow_left₀ (by positivity) hh 2]

end Melting.Fine.Scalar.Noise

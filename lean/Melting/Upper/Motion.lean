import Melting.Upper.ArrayNorm
import Melting.Upper.LocalActivity

/-! Contour estimates for changes of the simultaneously recentered
variables. We estimate differences directly, using ℓ¹ for their real
parts and ℓ² for the full change. -/
noncomputable section
open Orientation Real Finset
namespace Melting.Upper

variable {E F : Type} [Fintype E] [Fintype F] {κ K C t : ℝ} {n : ℕ}

def slope (K : ℝ) (n : ℕ) := 2*tiltCost K / n
lemma slope_nonneg (K : ℝ) (n : ℕ) : 0 ≤ slope K n :=
  div_nonneg (by have := tilt_pos K; positivity) (Nat.cast_nonneg _)

lemma Parameters.slope_small (H : Parameters K t C n) :
    12*t*slope K n ≤ 1/2 := by
  have hn : (0:ℝ) < n := by exact_mod_cast H.hn
  rw [slope,← mul_div_assoc,div_le_div_iff₀ hn (by norm_num)]
  linarith only [H.row]

lemma Parameters.slope_le (H : Parameters K t C n) : slope K n ≤ 2*tiltCost K :=
  div_le_self (mul_nonneg (by norm_num) (tilt_pos K).le) (by exact_mod_cast H.hn)

def change (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (u : F → V) (q : F → CV) :=
  tiltArray hk hu n q - tiltArray hk hu n (liftArray u)

structure Motion (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (t : ℝ)
    (c : F → E → ℝ) (u : F → V) (q b : F → CV) : Prop where
  incidence : RowsOK c
  close : ‖q-liftArray u‖ ≤ 2
  equation : q-liftArray u = b - faceMatrix t c (change hk hu n u q)

variable {hk : 1 ≤ κ} {hu : κ ≤ K} {c : F → E → ℝ} {u : F → V} {q b : F → CV}
    (H : Parameters K t C n) (h : Motion hk hu n t c u q b)
include H h

lemma Motion.step_l2 :
    l2 (change hk hu n u q) ≤ slope K n^2*l2 (q-liftArray u) := by
  rw [l2,l2,mul_sum]
  apply sum_le_sum
  intro i _
  have he := (face_bounds hk hu H.hn (x := u i) (q := q i)
    ((norm_le_pi_norm _ i).trans h.close) H.width_ok).1
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) he 2

lemma Motion.step_l1 :
    l1 (realField (change hk hu n u q)) ≤ slope K n*l1 (realField (q-liftArray u)) +
      tiltSecond K*l2 (q-liftArray u) := by
  rw [l1,l1,l2,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [realField,proj,norm_liftR]
  exact (face_bounds hk hu H.hn (x := u i) (q := q i)
    ((norm_le_pi_norm _ i).trans h.close) H.width_ok).2.1

theorem Motion.energy : l2 (q-liftArray u) ≤ 4*l2 b := by
  have hq := l2_sub b (faceMatrix t c (change hk hu n u q))
  rw [← h.equation] at hq
  have he : l2 (faceMatrix t c (change hk hu n u q)) ≤ (1/2:ℝ)^2 * l2 (q-liftArray u) := by
    apply (h.incidence.matrix_l2 _ _).trans
    apply (mul_le_mul_of_nonneg_left (h.step_l2 H) (sq_nonneg _)).trans
    rw [← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by have := H.ht; have := slope_nonneg K n; positivity) H.slope_small _) (l2_nonneg _)
  linarith

theorem Motion.tilt_energy :
    l2 (change hk hu n u q) ≤ 16*tiltCost K^2*l2 b := by
  apply (h.step_l2 H).trans
  apply (mul_le_mul (pow_le_pow_left₀ (slope_nonneg _ _) H.slope_le 2)
    (h.energy H) (l2_nonneg _) (sq_nonneg _)).trans
  exact le_of_eq (by ring)

theorem Motion.real_tilt (hb : realField b = 0) :
    l1 (realField (change hk hu n u q)) ≤ 8*tiltSecond K*l2 b := by
  have he := h.step_l1 H
  have hq : l1 (realField (q-liftArray u)) ≤ 12*t*l1 (realField (change hk hu n u q)) := by
    rw [h.equation,realField_sub,hb,zero_sub,realField_matrix]
    have hn (x : F → CV) : l1 (-x) = l1 x := by simp [l1]
    rw [hn]
    exact h.incidence.matrix_l1 H.ht _
  linarith only [he,mul_le_mul_of_nonneg_left hq (slope_nonneg K n),
    mul_le_mul_of_nonneg_right H.slope_small (l1_nonneg (realField (change hk hu n u q))),
    mul_le_mul_of_nonneg_left (h.energy H) (tiltSecond_pos K).le]

theorem Motion.real_center (hb : realField b = 0) :
    l1 (realField (q-liftArray u)) ≤ 96*t*tiltSecond K*l2 b := by
  have hn (x : F → CV) : l1 (-x) = l1 x := by simp [l1]
  rw [h.equation,realField_sub,hb,zero_sub,realField_matrix,hn]
  apply (h.incidence.matrix_l1 H.ht _).trans
  linarith only [mul_le_mul_of_nonneg_left (h.real_tilt H hb) H.ht.le]

end Melting.Upper

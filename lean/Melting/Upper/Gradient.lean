import Melting.Upper.Adjusted

/-! Subtract a constant rotation on each local support. -/
noncomputable section
open Orientation Real Finset
namespace Melting.Upper.Twist
open Gaussian

variable {m : ℕ}

def rotLin (z : T) := latticeCoords (J (lat z))
def gauge (m : ℕ) (r : ℝ) : GaugeChoice m :=
  fun _ x i => (r * height m x) • rotLin i

lemma local_gradient (hm : Large m) (r : ℝ) (x : T) (j : ℕ) (hj : j < layers m)
    (e : EdgeSet m) (he : grid x (tail e) ≤ j+1) :
    link (gauge m r j x) e = (r*height m x) • tangent e := by
  have h (i : T) (hi : grid x i ≤ layers m + 1) :
      zeroExtend (gauge m r j x) i = (r*height m x) • rotLin i := by
    unfold zeroExtend
    split
    · rfl
    next hn =>
      have hz : height m x = 0 := by_contra fun hh => hn (height_support hm hh hi)
      simp [hz]
  have h₁ : grid x (tail e) ≤ layers m+1 := by omega
  have h₂ : grid x (head e) ≤ layers m+1 := by have := grid_edge x e; omega
  rw [link,h _ h₂,h _ h₁,← smul_sub]
  congr 1
  rw [rotLin,rotLin,← coords_sub,tangent,dir,lat_sub]
  congr 1
  ext <;> simp [J]; ring

lemma discrepancy (hm : Large m) (r : ℝ) (x : T) (j : ℕ) (hj : j < layers m)
    (e : EdgeSet m) (he : grid x (tail e) ≤ j+1) :
    ‖diff (shift m r) (gauge m r j x) e‖ ≤
      2*|r| *|height m x-height m (tail e)| + ‖op (shift m r) e‖ := by
  rw [diff,local_gradient hm r x j hj e he,D,Pi.sub_apply,Pi.smul_apply,sub_right_comm]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · change ‖(r*height m (tail e)) • tangent e - (r*height m x) • tangent e‖ ≤ _
    rw [← sub_smul,← mul_sub,norm_smul,Real.norm_eq_abs,abs_mul,abs_sub_comm]
    apply (mul_le_mul_of_nonneg_left (tangent_bound _) (by positivity :
      0 ≤ |r| * |height m x-height m (tail e)|)).trans
    exact le_of_eq (by ring)
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)

lemma op_small' (hm : Large m) (r : ℝ) : ‖op (shift m r)‖ ≤ 16*|r| := by
  have hp : 1 ≤ √(m:ℝ) := one_le_sqrt.mpr (by linarith [hm.1])
  rw [← lift_norm_eq]
  exact (op_small hm _).trans (div_le_self (by positivity) hp)

lemma shift_admissible (hm : Large m) {r : ℝ} (hr : |r| ≤ 1/512) :
    Admissible (shift m r) (gauge m r) := by
  have hp : 1 ≤ √(m:ℝ) := one_le_sqrt.mpr (by linarith [hm.1])
  constructor
  · exact (curl_sup hm r).trans ((div_le_self (by positivity) hp).trans (by linarith))
  intro j hj x e he
  apply (discrepancy hm r x j hj e he).trans
  have hl : ((j+1:ℕ):ℝ) ≤ layers m := by exact_mod_cast hj
  have hh : |height m x-height m (tail e)| ≤ 4 := by
    apply (height_uniform hm _ _ _ he).trans
    rw [div_le_iff₀ (by linarith : (0:ℝ) < √m)]
    linarith [hm.2]
  linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg r),
    (norm_le_pi_norm (op (shift m r)) e).trans (op_small' hm r),hr]

lemma discrepancy_sq (hm : Large m) (r : ℝ) (x : T) (j : ℕ) (hj : j < layers m)
    (e : EdgeSet m) (he : grid x (tail e) ≤ j+1) :
    ‖diff (shift m r) (gauge m r j x) e‖^2 ≤
      128*r^2*(j+2:ℝ)^4*decay m x^2 + 2*‖op (shift m r) e‖^2 := by
  have hh : |height m x - height m (tail e)| ≤ 4*(j+2:ℝ)^2*decay m x := by
    apply (height_coarse m x _ _ he).trans
    apply mul_le_mul_of_nonneg_right _ (decay_pos _ _).le
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have ht := (discrepancy hm r x j hj e he).trans (add_le_add
    (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*|r|)) le_rfl)
  apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
  have h (u v : ℝ) : (u+v)^2 ≤ 2*u^2+2*v^2 := by linarith [sq_nonneg (u-v)]
  apply (h _ _).trans
  simp only [mul_pow,sq_abs]
  exact le_of_eq (by ring)

lemma drive_l2 (hm : Large m) (r : ℝ) : l2 (drive (shift m r)) ≤ 17280*r^2*(1+log m) :=
  curl_energy hm _

lemma shift_prior {t : ℝ} (hm : Large m) (ht : 0 < t) (r : ℝ) :
    prior t (shift m r) ≤ 1728*gamma t*r^2*(1+log m) := by
  unfold prior
  have h := inner_nonneg (op (shift m r))
  have hg := gamma_pos ht
  linarith only [mul_le_mul_of_nonneg_left h hg.le,mul_le_mul_of_nonneg_left (cost hm r) hg.le]

end Melting.Upper.Twist

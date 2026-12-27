import Orientation.Capacity

/-! The upper half of (1.5) for all β ≥ 1. Only one endpoint requires
clearance from the exterior. The constants do not involve the core. -/
noncomputable section
open Real
namespace Orientation

def testDisp (x : T) (n : ℕ) (v : V) (z : T) := profile x n z • v

lemma test_stiffness (Λ : Region) (x : T) (n : ℕ) (v : V) :
    stiffness Λ (testDisp x n v) ≤ 150 * n * sq v := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (profile_cost x n (edges Λ)) (sq_nonneg' v))
  unfold totalCost stiffness
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e _
  apply (sq_dot_le _ _).trans
  rw [dir_sq,one_mul]
  exact le_of_eq (by simp [sq,dot,d,testDisp,bondCost]; ring)

variable {w : Core} {w₀ β δ : ℝ} {v : V} {x y : T} {Λ : Region}

lemma position_at_scale (hw : admissibleCore w₀ w) (hb : 0 < β) (hv : reciprocal v)
    (hnv : v ≠ 0) (n : ℕ) (hn : n = 0 ∨
      (clearance Λ x (2 * (2:ℝ)^n) ∧ 2 * (2:ℝ)^n ≤ radius x y)) :
    gibbs Λ w β (position v x y) ≤ exp (-((n:ℝ)*sq v)/(600*β)) := by
  rcases hn with rfl | ⟨hcl,hr⟩
  · simpa [sq,dot] using variational_upper (Λ := Λ) (U := 0) hw hb
      (by simp) x y hv 1 (by norm_num)
  have hu : ∀ z, z ∉ Λ → testDisp x n v z = 0 := by
    intro z hz
    simp [testDisp,profile_outside (hcl z hz)]
  have hd : dot v (testDisp x n v x - testDisp x n v y) = (n:ℝ)*sq v := by
    simp [testDisp,profile_center,profile_outside hr,sq,dot]
    ring
  by_cases hz : n = 0
  · subst n
    simpa [sq,dot] using variational_upper (Λ := Λ) (U := 0) hw hb
      (by simp) x y hv 1 (by norm_num)
  have hs : 0 < sq v := lt_of_le_of_ne (sq_nonneg' _) fun he => hnv (sq_eq_zero.mp he.symm)
  let b := 75 * β * n * sq v
  have hp : 0 < b := by unfold b; positivity
  have hS : 0 ≤ stiffness Λ (testDisp x n v) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (variational_upper hw hb hu x y hv b hp).trans
  rw [hd,exp_le_exp,neg_div,neg_div,neg_le_neg_iff]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := mul_le_mul_of_nonneg_left (test_stiffness Λ x n v)
    (show 0 ≤ β*n*sq v by positivity)
  unfold b
  linarith only [hh]

def cutoffLoss (δ : ℝ) := 1 + log (6 / min 1 δ)
def upperK (δ : ℝ) (v : V) := exp (cutoffLoss δ * sq v / 600)

lemma choose_scale (hδ : 0 < δ) {r : ℝ} (hr : 1 ≤ r) :
    ∃ n : ℕ, (n = 0 ∨ 2*(2:ℝ)^n ≤ min 1 δ * r) ∧
      log (2+r) ≤ (n:ℝ) + cutoffLoss δ := by
  let d := min 1 δ
  have hd : 0 < d := lt_min zero_lt_one hδ
  have h : ∃ n : ℕ, (n = 0 ∨ 2*(2:ℝ)^n ≤ d*r) ∧ d*r/2 < (2:ℝ)^(n+1) := by
    by_cases h : 1 ≤ d*r/2
    · obtain ⟨n,hn,h'⟩ := exists_nat_pow_near h (show (1:ℝ) < 2 by norm_num)
      exact ⟨n,Or.inr (by linarith),h'⟩
    · exact ⟨0,Or.inl rfl,by norm_num; linarith⟩
  obtain ⟨n,hn,hn'⟩ := h
  refine ⟨n,hn,?_⟩
  have hu : 2+r ≤ 6/d * (2:ℝ)^(n+1) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith [mul_le_mul_of_nonneg_left hr hd.le]
  apply (log_le_log (by linarith : 0 < 2+r) hu).trans
  rw [log_mul (by positivity) (by positivity),log_pow]
  change _ ≤ (n:ℝ) + (1 + log (6/d))
  push_cast
  have h₂ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  linarith [mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ n+1 by positivity)]

lemma position_upper_left (hw : admissibleCore w₀ w) (hb : 1 ≤ β) (hv : reciprocal v)
    (hnv : v ≠ 0) (hr : 1 ≤ radius x y) (hδ : 0 < δ) (hcl : clearance Λ x (δ * radius x y)) :
    gibbs Λ w β (position v x y) ≤
      upperK δ v * (2 + radius x y) ^ (-(1/600:ℝ) * sq v / β) := by
  obtain ⟨n,hn,hl⟩ := choose_scale hδ hr
  have hp : 0 < β := by linarith
  apply le_trans (position_at_scale (Λ := Λ) (x := x) (y := y) hw hp hv hnv n (by
    apply hn.imp_right
    intro h
    exact ⟨fun z hz => h.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans
      (hcl z hz)),h.trans (mul_le_of_le_one_left (by linarith) (min_le_left _ _))⟩))
  have hd : 0 < min 1 δ := lt_min zero_lt_one hδ
  have hc : 0 ≤ cutoffLoss δ := by
    apply add_nonneg zero_le_one
    apply log_nonneg
    rw [le_div_iff₀ hd]
    linarith [min_le_left (1:ℝ) δ]
  rw [upperK,rpow_def_of_pos (by linarith : 0 < 2+radius x y),← exp_add,exp_le_exp]
  have h := mul_le_mul_of_nonneg_right
    (hl.trans (add_le_add_right (le_mul_of_one_le_left hc hb) _)) (sq_nonneg' v)
  field_simp
  linarith only [h]

lemma radius_symm (x y : T) : radius y x = radius x y := by
  unfold radius
  congr 1
  simp [sq,dot]
  ring

theorem position_upper (hw : admissibleCore w₀ w) (hb : 1 ≤ β) (hv : reciprocal v)
    (hnv : v ≠ 0) (hr : 1 ≤ radius x y) (hδ : 0 < δ)
    (hcl : clearance Λ x (δ * radius x y) ∨ clearance Λ y (δ * radius x y)) :
    gibbs Λ w β (position v x y) ≤
      upperK δ v * (2 + radius x y) ^ (-(1/600:ℝ) * sq v / β) := by
  rcases hcl with hx | hy
  · exact position_upper_left hw hb hv hnv hr hδ hx
  · have hs : position v x y = position v y x := by
      funext z
      rw [position,position,← cos_neg]
      congr 1
      simp [dot]
      ring
    rw [hs,← radius_symm]
    rw [← radius_symm] at hr hy
    exact position_upper_left hw hb hv hnv hr hδ hy

end Orientation

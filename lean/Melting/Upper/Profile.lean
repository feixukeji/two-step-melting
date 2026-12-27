import Melting.Upper.Grid

/-! A logarithmic rotation profile. Inner radius √m permits uniform
analyticity of every retained local term. -/
noncomputable section
open Orientation Real Finset
namespace Melting.Upper

def layers (m : ℕ) := ⌈20*log (2+m:ℝ)⌉₊
def Large (m : ℕ) := (4096:ℝ) ≤ m ∧ (layers m:ℝ)+2 ≤ √m

lemma eventually_large : ∃ N, ∀ m ≥ N, Large m := by
  refine ⟨10000000000,fun m hm => ?_⟩
  have h : (10000000000:ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨by linarith,?_⟩
  have hp : (0:ℝ) < m := by linarith
  have hr := log_le_log (by positivity : 0 < (2:ℝ)+m) (show 2+(m:ℝ) ≤ 2*m by linarith)
  rw [log_mul (by norm_num) hp.ne'] at hr
  have hh := log_le_sub_one_of_pos (by positivity : 0 < √(√(m:ℝ)))
  rw [log_sqrt (by positivity),log_sqrt hp.le] at hh
  have h1 : 0 ≤ 20*log (2+(m:ℝ)) :=
    mul_nonneg (by norm_num) (log_nonneg (by linarith))
  have h2 : 100000 ≤ √(m:ℝ) := by
    rw [Real.le_sqrt (by norm_num) hp.le]; linarith
  have h3 : 300 ≤ √(√(m:ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  unfold layers
  nlinarith [Nat.ceil_lt_add_one h1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    Real.sq_sqrt (Real.sqrt_nonneg (m:ℝ))]

def radial (m : ℕ) (x : T) := max (√(m:ℝ)) (1+grid 0 x)
def decay (m : ℕ) (x : T) := 1 / radial m x
def height (m : ℕ) (x : T) := 4 * max 0 (log ((m:ℝ)/8) - log (radial m x))

lemma radial_one (m : ℕ) (x : T) : 1 ≤ radial m x :=
  le_trans (by simp : (1:ℝ) ≤ 1+grid 0 x) (le_max_right _ _)
lemma radial_pos (m : ℕ) (x : T) : 0 < radial m x := one_pos.trans_le (radial_one _ _)
lemma decay_pos (m : ℕ) (x : T) : 0 < decay m x := one_div_pos.mpr (radial_pos _ _)
lemma decay_le {m : ℕ} (hm : Large m) (x : T) : decay m x ≤ 1/√(m:ℝ) :=
  one_div_le_one_div_of_le (by have := hm.1; positivity) (le_max_left _ _)

lemma radial_change (m : ℕ) (x y : T) : radial m x ≤ radial m y + grid x y := by
  have hd : (grid 0 x:ℝ) ≤ grid 0 y + (grid x y:ℝ) := by
    exact_mod_cast (show grid 0 x ≤ grid 0 y + grid x y by
      simpa only [grid_symm y x] using grid_triangle 0 y x)
  unfold radial
  apply max_le
  · exact le_add_of_le_of_nonneg (le_max_left _ _) (by positivity)
  · linarith [le_max_right (√m:ℝ) (1+grid 0 y)]

lemma log_radial (m : ℕ) (x y : T) : log (radial m x)-log (radial m y) ≤
    grid x y * decay m y := by
  have hy := radial_pos m y
  rw [← log_div (radial_pos _ _).ne' hy.ne']
  apply (log_le_sub_one_of_pos (div_pos (radial_pos _ _) hy)).trans
  rw [decay]
  field_simp
  linarith [radial_change m x y]

lemma height_variation (m : ℕ) (x y : T) :
    |height m x - height m y| ≤ 4*grid x y * max (decay m x) (decay m y) := by
  have h := log_radial m x y
  have g := log_radial m y x
  rw [grid_symm y x] at g
  have h0 := Nat.cast_nonneg (α := ℝ) (grid x y)
  have h1 := h.trans (mul_le_mul_of_nonneg_left (le_max_right (decay m x) _) h0)
  have h2 := g.trans (mul_le_mul_of_nonneg_left (le_max_left _ (decay m y)) h0)
  have hp := mul_nonneg h0 ((decay_pos m x).le.trans (le_max_left _ (decay m y)))
  unfold height
  rw [abs_sub_le_iff]
  rcases le_total 0 (log ((m:ℝ)/8) - log (radial m x)) with hx|hx <;>
    rcases le_total 0 (log ((m:ℝ)/8) - log (radial m y)) with hy|hy <;>
    simp only [max_eq_right hx,max_eq_left hx,max_eq_right hy,max_eq_left hy] <;>
    constructor <;> linarith

lemma height_coarse (m : ℕ) (x y : T) (k : ℕ) (hk : grid x y ≤ k) :
    |height m x - height m y| ≤ 4*(k:ℝ)*(1+k)*decay m x := by
  have hx := radial_pos m x
  have hy := radial_pos m y
  have hs := radial_change m x y
  have h1 := radial_one m y
  have hk' : (grid x y:ℝ) ≤ k := by exact_mod_cast hk
  have he : max (decay m x) (decay m y) ≤ (1+k)*decay m x := by
    apply max_le
    · exact le_mul_of_one_le_left (decay_pos _ _).le (by simp)
    · unfold decay
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  apply (height_variation m x y).trans
  rw [mul_assoc (4*(k:ℝ))]
  exact mul_le_mul (by gcongr) he ((decay_pos _ x).le.trans (le_max_left _ _)) (by positivity)

lemma height_uniform {m : ℕ} (hm : Large m) (x y : T) (k : ℕ) (hk : grid x y ≤ k) :
    |height m x - height m y| ≤ 4*(k:ℝ)/√m := by
  apply (height_variation m x y).trans
  rw [div_eq_mul_one_div (4*(k:ℝ))]
  have hk' : (grid x y:ℝ) ≤ k := by exact_mod_cast hk
  exact mul_le_mul (by gcongr) (max_le (decay_le hm _) (decay_le hm _))
    ((decay_pos _ x).le.trans (le_max_left _ _)) (by positivity)

lemma height_support {m : ℕ} (hm : Large m) {x y : T} (h : height m x ≠ 0)
    (hy : grid x y ≤ layers m+1) : y ∈ hex m := by
  have hp : (0:ℝ) < m := by linarith [hm.1]
  have hr : radial m x < m/8 := by
    by_contra! hn
    exact h (by unfold height; rw [max_eq_left (sub_nonpos.mpr (log_le_log (by positivity) hn)),mul_zero])
  have hx := (le_max_right (√(m:ℝ)) (1+grid 0 x)).trans_lt hr
  have hy' : (grid x y:ℝ) ≤ layers m + (1:ℝ) := by exact_mod_cast hy
  have ht : (grid 0 y:ℝ) ≤ grid 0 x + (grid x y:ℝ) := by exact_mod_cast grid_triangle 0 x y
  have hl : 8*√(m:ℝ) ≤ m := by
    have h₁ : (64:ℝ) ≤ √m := by rw [le_sqrt (by norm_num) hp.le]; linarith [hm.1]
    nlinarith [sq_sqrt hp.le]
  have hs : (2:ℤ)*grid 0 y < m := by exact_mod_cast
    (show (2:ℝ)*grid 0 y < m by linarith [hm.2])
  have hh := grid_le.mp (le_refl (grid 0 y))
  rw [hex_mem]
  simp only [Prod.fst_zero,Prod.snd_zero,sub_zero,abs_le,abs_lt] at hh ⊢
  omega

lemma height_source {m : ℕ} (hm : Large m) :
    log ((m:ℝ)/10/Upper.inner m) ≤ height m 0 := by
  have hp : (0:ℝ) < m := by linarith [hm.1]
  have hi : 1 ≤ Upper.inner m := by
    have hl := log_pos (by linarith : (1:ℝ)<2+m)
    have hn : 0 < ⌈10*log (2+(m:ℝ))⌉₊ := Nat.ceil_pos.mpr (by positivity)
    have hh : (1:ℝ) ≤ ⌈10*log (2+(m:ℝ))⌉₊ := by exact_mod_cast hn
    unfold Upper.inner; linarith
  apply (log_le_log (by have := hi; positivity : 0 < (m:ℝ)/10/Upper.inner m)
    (show (m:ℝ)/10/Upper.inner m ≤ m from
      (div_le_self (by positivity) hi).trans (by linarith))).trans
  have hh : log (8:ℝ) * 4 ≤ log m := by
    rw [mul_comm,show (4:ℝ) = (↑(4:ℕ):ℝ) by norm_num,← log_pow]
    exact log_le_log (by positivity) (by linarith [hm.1])
  have hr : radial m 0 = √m := by
    simp [radial,max_eq_left (one_le_sqrt.mpr (show (1:ℝ) ≤ m by linarith [hm.1]))]
  rw [height,hr,log_div hp.ne' (by norm_num),log_sqrt hp.le]
  linarith [le_max_right (0:ℝ) (log m-log 8-log m/2)]

end Melting.Upper

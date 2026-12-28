import Melting.BondMean

/-! A positive expansion of the periodized bond weight. All estimates use
real Gaussian supporting lines and unit shifts, including the uniform
second difference for the (small) remainder. -/
noncomputable section
open Orientation Real MeasureTheory
namespace Melting.Fine.Strain

def atom (r : ℝ) (x : V) (m : T) :=
  exp (-r*((x.1-m.1)^2+(x.2-m.2)^2))
def kernel (r : ℝ) (x : V) := ∑' m, atom r x m

variable {r : ℝ}

lemma atom_sum (hr : 0 < r) (x : V) : Summable (atom r x) := by
  have h (t : ℝ) : Summable fun n : ℤ => exp (-r*(t-n)^2) := by
    have hs := (Hot.direct_sum (div_pos hr pi_pos) 0 (-t)).norm
    refine hs.congr fun n => ?_
    simp only [Hot.direct,norm_mul,Hot.phase_norm,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (exp_pos _),neg_mul,mul_div_cancel₀ _ pi_ne_zero]
    congr 1; ring
  refine ((h x.1).mul_of_nonneg (h x.2) (fun _ => exp_nonneg _) (fun _ => exp_nonneg _)).congr
    fun m => ?_
  rw [atom,← exp_add,mul_add]

lemma kernel_pos (hr : 0 < r) (x) : 0 < kernel r x :=
  (atom_sum hr x).tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)

def cast (m : T) : V := (m.1,m.2)

lemma periodic (r : ℝ) (x : V) (m : T) : kernel r (x + cast m) = kernel r x := by
  unfold kernel
  rw [← (Equiv.addRight m).tsum_eq (atom r (x+cast m))]
  apply tsum_congr
  intro n
  simp [atom,cast]

private lemma lower (hr : 0 < r) (x y : V) :
    (1-r*(y.1^2+y.2^2+|y.1|+|y.2|)) * kernel r x ≤ kernel r (x+y) := by
  let d := fun t : ℝ => if 0 ≤ t then (-1 : ℤ) else 1
  let i : T := (d y.1,0)
  let j : T := (0,d y.2)
  have hd (t : ℝ) : |t| * d t = -t ∧ (d t : ℝ)^2 = 1 := by
    unfold d; split
    next h => simp [abs_of_nonneg h]
    next h => simp [abs_of_neg (lt_of_not_ge h)]
  have H (m : T) (z : V) :
      atom r x m * (1-r*(z.1^2+z.2^2+2*(x.1-m.1)*z.1+2*(x.2-m.2)*z.2)) ≤
      atom r (x+z) m := by
    unfold atom
    rw [← le_div_iff₀' (exp_pos _),← exp_sub]
    refine le_trans (le_of_eq ?_) (add_one_le_exp _)
    simp; ring
  have hs (m : T) :
      (1-r*(y.1^2+y.2^2+|y.1|+|y.2|)+|y.1|+|y.2|) * atom r x m ≤
      atom r (x+y) m + |y.1| * atom r (x+cast i) m + |y.2| * atom r (x+cast j) m := by
    have h₁ := mul_le_mul_of_nonneg_left (H m (cast i)) (abs_nonneg y.1)
    have h₂ := mul_le_mul_of_nonneg_left (H m (cast j)) (abs_nonneg y.2)
    simp only [cast,i,j,Int.cast_zero,(hd _).2] at h₁ h₂ ⊢
    linear_combination H m y + h₁ + h₂ +
      2*r*atom r x m*(x.1-m.1)*(hd y.1).1 + 2*r*atom r x m*(x.2-m.2)*(hd y.2).1
  have ht := Summable.tsum_le_tsum hs ((atom_sum hr x).mul_left _)
    (((atom_sum hr (x+y)).add ((atom_sum hr (x+cast i)).mul_left _)).add
      ((atom_sum hr (x+cast j)).mul_left _))
  rw [tsum_mul_left,((atom_sum hr (x+y)).add ((atom_sum hr (x+cast i)).mul_left _)).tsum_add
    ((atom_sum hr (x+cast j)).mul_left _),(atom_sum hr (x+y)).tsum_add
    ((atom_sum hr (x+cast i)).mul_left _),tsum_mul_left,tsum_mul_left] at ht
  simp only [show ∀ u, (∑' m, atom r u m) = kernel r u from fun _ => rfl] at ht
  rw [periodic,periodic] at ht
  linarith only [ht]

private lemma symmetric (hr : 0 < r) (x y : V) :
    2*(1-r*(y.1^2+y.2^2)) * kernel r x ≤ kernel r (x+y) + kernel r (x+ -y) := by
  unfold kernel
  rw [← (atom_sum hr _).tsum_add (atom_sum hr _),← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun m => ?_) ((atom_sum hr x).mul_left _)
    ((atom_sum hr _).add (atom_sum hr _))
  rw [← le_div_iff₀ (show 0 < atom r x m from exp_pos _),add_div]
  unfold atom
  rw [← exp_sub,← exp_sub]
  refine le_trans (le_of_eq ?_) (add_le_add (add_one_le_exp _) (add_one_le_exp _))
  simp; ring

def eps : ℝ := 1/1000000
def level (r : ℝ) := (1-2*eps)*kernel r 0
def small (r : ℝ) (x : V) := kernel r x / level r - 1

lemma level_pos (hr : 0 < r) : 0 < level r :=
  mul_pos (by norm_num [eps]) (kernel_pos hr _)

lemma small_periodic (r : ℝ) (x : V) (m : T) : small r (x + cast m) = small r x := by
  rw [small,periodic,small]

lemma small_meas (r : ℝ) : Measurable (small r) := by
  apply Measurable.sub _ measurable_const
  apply Measurable.div_const
  exact Measurable.tsum fun m => by unfold atom; fun_prop

lemma small_bounds (hr : 0 < r) (hu : r ≤ eps/4) (x : V) :
    eps ≤ small r x ∧ small r x ≤ 1/65536 := by
  have h (u v : V) : (1-eps) * kernel r u ≤ kernel r v := by
    let m : T := (-⌊v.1-u.1⌋,-⌊v.2-u.2⌋)
    let z := v + cast m - u
    have hz : 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 := by
      simp only [z,cast,m,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Int.cast_neg]
      exact ⟨by linarith [Int.floor_le (v.1-u.1)],by linarith [Int.lt_floor_add_one (v.1-u.1)],
        by linarith [Int.floor_le (v.2-u.2)],by linarith [Int.lt_floor_add_one (v.2-u.2)]⟩
    have he : z.1^2+z.2^2+|z.1|+|z.2| ≤ 4 := by
      rw [abs_of_nonneg hz.1,abs_of_nonneg hz.2.2.1]; nlinarith [hz.2.1,hz.2.2.2]
    have hh := lower hr u z
    rw [show u+z = v+cast m by unfold z; abel,periodic] at hh
    exact le_trans (mul_le_mul_of_nonneg_right
      (by linarith [mul_le_mul_of_nonneg_left he hr.le]) (kernel_pos hr u).le) hh
  rw [small,le_sub_iff_add_le,le_div_iff₀ (level_pos hr),sub_le_iff_le_add,
    div_le_iff₀ (level_pos hr),level]
  have h₀ := h 0 x
  have hx := h x 0
  unfold eps at *
  constructor <;> linarith [kernel_pos hr x]

lemma small_nonneg (hr : 0 < r) (hu : r ≤ eps/4) (x) : 0 ≤ small r x :=
  le_trans (by norm_num [eps]) (small_bounds hr hu x).1

private lemma pair {a b c q d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : d^2 ≤ 2*q) (h₁ : a*(1-q-d) ≤ b) (h₂ : a*(1-q-d) ≤ c)
    (h₃ : 2*a*(1-q) ≤ b+c) : (1-16*q)*a^2 ≤ b*c := by
  by_cases h : 1/16 ≤ q
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (mul_nonneg hb hc)
  have ht : 0 ≤ a*(1-q-d) := mul_nonneg ha (by nlinarith [sq_nonneg (d-1/2)])
  have hn := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  have hq : 0 ≤ q := by nlinarith
  linarith only [hn,mul_le_mul_of_nonneg_left h₃ ht,mul_le_mul_of_nonneg_left hd (sq_nonneg a),
    mul_nonneg (sq_nonneg a) hq,sq_nonneg (a*q)]

theorem small_pair (hr : 0 < r) (hu : r ≤ eps/4) (x y : V) :
    (1-16*(y.1^2+y.2^2))*small r x ^2 ≤ small r (x+y)*small r (x+ -y) := by
  have hp := level_pos hr
  have he : r * (kernel r x / level r) ≤ small r x := by
    have H := small_bounds hr hu x
    unfold small eps at *
    nlinarith [H.1,H.2]
  have aux (z : V) :
      small r x * (1-(z.1^2+z.2^2)-(|z.1|+|z.2|)) ≤ small r (x+z) := by
    have hi := div_le_div_of_nonneg_right (lower hr x z) hp.le
    rw [mul_div_assoc] at hi
    have hm := mul_le_mul_of_nonneg_right he
      (show 0 ≤ z.1^2+z.2^2+|z.1|+|z.2| by positivity)
    unfold small at *
    linarith only [hi,hm]
  apply pair (d := |y.1|+|y.2|) (small_nonneg hr hu _) (small_nonneg hr hu _)
    (small_nonneg hr hu _) _ (aux y) (by simpa using aux (-y))
  · have hi := div_le_div_of_nonneg_right (symmetric hr x y) hp.le
    rw [mul_div_assoc,add_div] at hi
    have hm := mul_le_mul_of_nonneg_right he (show 0 ≤ y.1^2+y.2^2 by positivity)
    unfold small at *
    linarith only [hi,hm]
  · linarith [sq_nonneg (|y.1|-|y.2|),sq_abs y.1,sq_abs y.2]

end Melting.Fine.Strain

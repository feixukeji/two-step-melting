import Melting.StatementFine
import Orientation.Infinite.Fourier
import Orientation.Green
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The low frequency symbol of the sum of the two face circulations. -/
noncomputable section
open Orientation Orientation.Infinite Real
namespace Melting.Fine.Lower

lemma area_sq : area^2 = 3/4 := by
  rw [area,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num
lemma area_pos : 0 < area := by unfold area; positivity
lemma area_le : area ≤ 1 := by nlinarith [area_sq]
lemma area_ge : 1/2 ≤ area := by nlinarith [area_sq,area_pos]

def Q (k : V) := k.1^2 + k.2^2 - k.1*k.2
def diff (p : ℝ) := phase (-p) - 1
def D (k : V) := (‖diff k.1‖^2 + ‖diff k.2‖^2 + ‖diff (k.1-k.2)‖^2) / 2

lemma Q_eq (k : V) : Q k = (k.1^2 + k.2^2 + (k.1-k.2)^2)/2 := by unfold Q; ring
lemma Q_lower (k : V) : (k.1^2+k.2^2)/2 ≤ Q k := by rw [Q_eq]; linarith [sq_nonneg (k.1-k.2)]
lemma Q_nonneg (k : V) : 0 ≤ Q k := le_trans (by positivity) (Q_lower k)
lemma Q_zero {k : V} (h : Q k = 0) : k = 0 := by
  have hh := Q_lower k
  exact Prod.ext (show k.1 = 0 by nlinarith [sq_nonneg k.2])
    (show k.2 = 0 by nlinarith [sq_nonneg k.1])

lemma chord (p : ℝ) : ‖phase p - 1‖^2 = 2 - 2*cos p := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_one,
    Complex.normSq_eq_norm_sq,norm_phase]
  simp [phase,Complex.exp_re]; ring

lemma diff_sq (p : ℝ) : ‖diff p‖^2 = 2 - 2*cos p := by rw [diff,chord,cos_neg]

lemma diff_sub (p q : ℝ) : ‖diff (p-q)‖ = ‖diff p - diff q‖ := by
  rw [← mul_one ‖diff (p-q)‖,← norm_phase (-q),← norm_mul]
  congr 1
  rw [diff,sub_mul,one_mul,← phase_add,show -(p-q)+ -q = -p by ring]
  simp [diff]

lemma diff_lower (p : ℝ) : p^2 ≤ ‖diff p‖^2 + (p^2)^2 := by
  by_cases hp : |p| ≤ 1
  · have hh := (abs_le.mp (cos_bound hp)).2
    rw [show |p|^4 = (p^2)^2 by rw [← sq_abs p]; ring] at hh
    rw [diff_sq]
    linarith only [hh,sq_nonneg (p^2)]
  have h : 1 ≤ p^2 := by nlinarith [sq_abs p]
  nlinarith [sq_nonneg ‖diff p‖]

lemma diff_coarse {p : ℝ} (hp : |p| ≤ π) : 4*p^2 ≤ π^2 * ‖diff p‖^2 := by
  rw [diff_sq]
  have hh := cos_le_one_sub_mul_cos_sq hp
  field_simp at hh
  linarith

lemma Q_coarse {k : V} (hk : k ∈ bz) : Q k ≤ π^2 * D k := by
  have hp : |k.1| ≤ π := abs_le.mpr ⟨hk.1.1,hk.1.2.le⟩
  have hq : |k.2| ≤ π := abs_le.mpr ⟨hk.2.1,hk.2.2.le⟩
  unfold Q D
  linarith only [diff_coarse hp,diff_coarse hq,sq_nonneg (k.1+k.2),sq_nonneg k.1,
    sq_nonneg k.2,mul_nonneg (sq_nonneg π) (sq_nonneg ‖diff (k.1-k.2)‖)]

lemma Q_fine (k : V) : Q k ≤ D k + 6*(Q k)^2 := by
  have h (t : ℝ) (ht : t^2 ≤ 2*Q k) : t^2 ≤ ‖diff t‖^2 + 4*(Q k)^2 := by
    linarith only [diff_lower t,pow_le_pow_left₀ (sq_nonneg _) ht 2]
  have hp := h k.1 (by rw [Q_eq]; linarith [sq_nonneg k.2,sq_nonneg (k.1-k.2)])
  have hq := h k.2 (by rw [Q_eq]; linarith [sq_nonneg k.1,sq_nonneg (k.1-k.2)])
  have hr := h (k.1-k.2) (by rw [Q_eq]; linarith [sq_nonneg k.1,sq_nonneg k.2])
  unfold D; linarith only [hp,hq,hr,Q_eq k]

lemma D_pos {k : V} (hk : k ∈ bz) (h : 0 < Q k) : 0 < D k :=
  pos_of_mul_pos_right (h.trans_le (Q_coarse hk)) (sq_nonneg π)

lemma inv_D {k : V} (hk : k ∈ bz) (h : 0 < Q k) :
    1 / √(D k) ≤ 1 / √(Q k) + √(6*π^2) := by
  have hd := D_pos hk h
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,one_pow,sq_sqrt hd.le,add_sq,div_pow,one_pow,sq_sqrt h.le,
    sq_sqrt (by positivity : 0 ≤ 6*π^2)]
  have hh : 1 / D k ≤ 1 / Q k + 6*π^2 := by
    field_simp
    linarith only [Q_fine k,mul_le_mul_of_nonneg_right (Q_coarse hk) h.le]
  exact hh.trans (by gcongr; exact le_add_of_nonneg_right (by positivity))

lemma D_identity (k : V) : ‖-(area:ℂ) * diff k.1‖^2 +
    ‖diff k.1/2 - diff k.2‖^2 = D k := by
  rw [D,diff_sub,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,area_sq]
  simp only [complex_sq,Complex.sub_re,Complex.sub_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
  ring

def osc (x y : T) (k : V) := ‖chi k x - chi k y‖^2
def arg (x y : T) (k : V) := k.1 * ((x.1:ℝ)-y.1) + k.2 * ((x.2:ℝ)-y.2)

lemma osc_eq (x y : T) (k : V) : osc x y k = 2 - 2*cos (arg x y k) := by
  have he : chi k x - chi k y = (phase (arg x y k) - 1) * chi k y := by
    rw [sub_mul,one_mul,chi,chi,← phase_add]
    congr 2; simp [arg,dot]; ring
  rw [osc,he,norm_mul,norm_chi,mul_one,chord]

lemma osc_le (x y : T) (k : V) : osc x y k ≤ 4 := by
  rw [osc_eq]; linarith [neg_one_le_cos (arg x y k)]

lemma osc_small (x y : T) (k : V) : osc x y k ≤ 16 * (2 + radius x y)^2 * Q k := by
  have hn : 0 ≤ radius x y := sqrt_nonneg _
  obtain ⟨hp,hq⟩ := coord_bound x y
  let d := (x.1:ℝ)-y.1
  let e := (x.2:ℝ)-y.2
  have hd : d^2 ≤ (2*radius x y)^2 := sq_le_sq.mpr (hp.trans (le_abs_self _))
  have he : e^2 ≤ (2*radius x y)^2 := sq_le_sq.mpr (hq.trans (le_abs_self _))
  rw [osc_eq]
  apply le_trans (b := (arg x y k)^2) (by linarith [one_sub_sq_div_two_le_cos (x := arg x y k)])
  apply le_trans _ (mul_le_mul_of_nonneg_left (Q_lower k) (by positivity))
  change (k.1*d + k.2*e)^2 ≤ _
  linarith only [sq_nonneg (k.1*d-k.2*e),mul_le_mul_of_nonneg_left hd (sq_nonneg k.1),
    mul_le_mul_of_nonneg_left he (sq_nonneg k.2),
    mul_nonneg (by linarith : 0 ≤ 1+radius x y) (add_nonneg (sq_nonneg k.1) (sq_nonneg k.2))]

end Melting.Fine.Lower

import Orientation.Joint.Truncation

/-! A finite positive mixture on the primal lattice. Both orientations are
listed, so no choice of representatives of nonzero pairs is needed. -/
noncomputable section
open MeasureTheory Real
namespace Orientation

lemma lattice_gap {m : T} (hm : m ≠ 0) : 1 ≤ sq (lat m) := by
  have hp : (0:ℤ) < m.1 ^ 2 + m.1 * m.2 + m.2 ^ 2 := by
    have hh : m.1 ≠ 0 ∨ m.2 ≠ 0 := by
      by_contra! h
      exact hm (Prod.ext h.1 h.2)
    rcases hh with h|h <;>
      nlinarith [sq_pos_of_ne_zero h,sq_nonneg (m.1+m.2)]
  rw [lattice_square]
  exact_mod_cast (show 1 ≤ m.1 ^ 2 + m.1 * m.2 + m.2 ^ 2 by omega)

lemma taxicab_le_sq (m : T) : taxicab m ≤ 2 * sq (lat m) := by
  have h (k : ℤ) : ‖k‖ ≤ (k:ℝ)^2 := by
    rw [Int.norm_eq_abs,← Int.cast_abs]
    have hl : |k| ≤ k^2 := by
      rcases le_or_gt 1 |k| with hk|hk
      · nlinarith [mul_le_mul_of_nonneg_left hk (abs_nonneg k),sq_abs k]
      · have : |k| = 0 := by have := abs_nonneg k; omega
        rw [this]
        exact sq_nonneg _
    exact_mod_cast hl
  rw [taxicab,lattice_square]
  linarith [h m.1,h m.2,sq_nonneg ((m.1:ℝ)+m.2)]

def lotteryMass := 1 + ∑' m : T, exp (-taxicab m)
def ticket (m : T) := exp (-taxicab m) / lotteryMass
def localLoss := 2 + lotteryMass

lemma lotteryMass_pos : 0 < lotteryMass :=
  add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg fun _ => exp_nonneg _)

lemma ticket_pos (m : T) : 0 < ticket m := div_pos (exp_pos _) lotteryMass_pos

lemma ticket_sum (D : Finset T) : ∑ m ∈ D, ticket m ≤ 1 := by
  unfold ticket
  rw [← Finset.sum_div, div_le_iff₀ lotteryMass_pos,one_mul]
  have h : Summable (fun m : T => exp (-taxicab m)) := by
    simpa [Real.norm_eq_abs,abs_of_pos,exp_pos] using integrable_count_iff.mp latticeTail
  exact (h.sum_le_tsum D (fun _ _ => exp_nonneg _)).trans (le_add_of_nonneg_left zero_le_one)

def localK (w : Core) (β : ℝ) (m : T) := atom w β m / ticket m

lemma localK_nonneg (w : Core) (β : ℝ) (m : T) : 0 ≤ localK w β m := by
  refine div_nonneg ?_ (ticket_pos m).le
  unfold atom
  split <;> positivity

theorem localK_bound {w : Core} {w₀ β : ℝ} (hw : admissibleCore w₀ w)
    (hb : 0 < β) {m : T} (hm : m ≠ 0) :
    localK w β m ≤ exp (-(β*w₀-localLoss) * sq (lat m)) := by
  rw [localK,div_le_iff₀ (ticket_pos m),ticket,← mul_div_assoc,le_div_iff₀ lotteryMass_pos,
    ← exp_add]
  unfold atom
  split
  · rw [zero_mul]; exact exp_nonneg _
  next hf =>
    have hl := (ENNReal.ofReal_le_iff_le_toReal hf).mp (hw.2.2.2 m)
    apply le_trans (mul_le_mul_of_nonneg_left
      (show lotteryMass ≤ exp lotteryMass by linarith [add_one_le_exp lotteryMass]) (exp_nonneg _))
    rw [← exp_add,exp_le_exp,localLoss]
    linarith only [mul_le_mul_of_nonneg_left hl hb.le,taxicab_le_sq m,
      mul_le_mul_of_nonneg_left (lattice_gap hm) lotteryMass_pos.le]

def spike {ι : Type} [DecidableEq ι] (a m : ι) : ℝ := if m = a then 1 else 0
def pairAtom (a : T) (K : ℝ) (m : T) :=
  spike 0 m + K / 2 * (spike a m + spike (-a) m)

lemma sum_spike (D : Finset T) (g : T → ℝ) (m : T) :
    ∑ a ∈ D, g a * spike a m = if m ∈ D then g m else 0 := by
  simp [spike]

theorem local_mixture {w₀ : ℝ} {w : Core} (hw : admissibleCore w₀ w) (β : ℝ)
    (D : Finset T) (h₀ : 0 ∈ D) (hs : ∀ m, -m ∈ D ↔ m ∈ D) (m : T) :
    (if m ∈ D then atom w β m else 0) =
      (1 - ∑ a ∈ D.erase 0, ticket a) * spike 0 m +
      ∑ a ∈ D.erase 0, ticket a * pairAtom a (localK w β a) m := by
  have he (a : T) : ticket a * pairAtom a (localK w β a) m =
      ticket a * spike 0 m + (atom w β a / 2 * spike a m + atom w β a / 2 * spike a (-m)) := by
    have ht := (ticket_pos a).ne'
    have h : spike (-a) m = spike a (-m) := by simp [spike,neg_eq_iff_eq_neg]
    rw [pairAtom,h,localK]
    field_simp
  have hn : atom w β (-m) = atom w β m := by simp [atom,hw.2.2.1]
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
    sum_spike _ (fun a => atom w β a / 2),sum_spike _ (fun a => atom w β a / 2),hn]
  by_cases hm : m = 0
  · subst m
    simp [h₀,spike,atom,hw.2.1]
  by_cases hd : m ∈ D <;> simp [spike,hm,hd,hs]

end Orientation

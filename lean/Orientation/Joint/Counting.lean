import Orientation.Joint.Selection

/-! A discrete rectangle estimate for the two packing profiles.
The strides are 12 and 18, so twice the second sample controls the first. -/
noncomputable section
open Finset
namespace Orientation.Joint

def selected (S : Finset Face) (k : ℕ) :=
  (range (level S / 12)).sigma (good S k)
def count (k : ℕ) (b : Block) := (selected b.S k).card
def total (k : ℕ) (S : Finset Face) := budget S (stop k S + 1)

lemma budget_mono (S : Finset Face) {i j : ℕ} (h : i ≤ j) : budget S i ≤ budget S j :=
  sum_le_sum_of_subset (range_mono h)

lemma budget_le (S : Finset Face) (i : ℕ) : budget S i ≤ i * S.card := by
  calc
    _ ≤ ∑ _ ∈ range i, S.card := sum_le_sum fun j _ => number_le S j
    _ = _ := by simp

lemma budget_ge {S : Finset Face} (hS : S.Nonempty) (n : ℕ) :
    n ≤ budget S n := by
  simpa [budget] using (sum_le_sum (s := range n) (f := fun _ => 1) (g := number S)
    fun i _ => number_pos hS i)

lemma rectangles (S : Finset Face) (a b : ℕ) :
    budget S a + b * number S (a+b) ≤ budget S (a+b) ∧
    budget S (a+b) ≤ budget S a + b * number S a := by
  unfold budget
  rw [sum_range_add]
  have hh : ∀ n, ∑ _ ∈ range b, number S n = b * number S n := by simp
  constructor
  · rw [← hh]
    exact Nat.add_le_add_left (sum_le_sum fun i hi => number_anti S
      (Nat.add_le_add_left (mem_range.mp hi).le _)) _
  · rw [← hh]
    exact Nat.add_le_add_left (sum_le_sum fun i _ => number_anti S (by omega)) _

private lemma outer_sum (S : Finset Face) (k n : ℕ) :
    budget S (k+10+18*n) ≤ budget S (k+10) +
      18 * ∑ t ∈ range n, number S (k+18*t+10) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,← add_assoc,sum_range_succ,mul_add,← add_assoc]
    apply (rectangles S _ 18).2.trans
    rw [show k+18*n+10 = k+10+18*n by omega]
    exact Nat.add_le_add_right ih _

private lemma inner_sum (S : Finset Face) (n : ℕ) :
    12 * ∑ t ∈ range n, number S (12*t) ≤ 12 * S.card + budget S (12*n) := by
  have aux (m : ℕ) : 12 * ∑ t ∈ range (m+1), number S (12*t) ≤
      12 * S.card + budget S (12*m) := by
    induction m with
    | zero => simpa [budget] using Nat.mul_le_mul_left 12 (number_le S 0)
    | succ m ih =>
      rw [sum_range_succ,mul_add,Nat.mul_succ]
      have h := (rectangles S (12*m) 12).1
      omega
  exact (Nat.mul_le_mul_left 12 (sum_le_sum_of_subset (range_mono (Nat.le_succ n)))).trans
    (aux n)

theorem count_tests (S : Finset Face) (k : ℕ) :
    total k S ≤ (4*k+5000) * (S.card + (selected S k).card) := by
  let n := level S / 12
  let L := total k S
  let M := (selected S k).card
  let I := ∑ t ∈ range n, number S (12*t)
  let O := ∑ t ∈ range n, number S (k+18*t+10)
  have hm : 2*O ≤ M+I := by
    unfold O M I selected
    rw [card_sigma,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun t _ => good_count S k t
  have hi : 12*I ≤ 12*S.card + L := by
    apply (inner_sum S n).trans
    exact Nat.add_le_add_left (budget_mono S (by unfold stop n; omega)) _
  have ho : L ≤ (k+28)*S.card + 18*O := by
    have ht : stop k S+1 ≤ k+10+18*n+18 := by unfold stop n; omega
    apply (budget_mono S ht).trans
    apply (rectangles S _ 18).2.trans
    have hu : budget S (k+10+18*n) ≤ budget S (k+10)+18*O := outer_sum S k n
    have h₁ := budget_le S (k+10)
    have h₂ := number_le S (k+10+18*n)
    rw [add_mul] at h₁ ⊢
    omega
  change L ≤ (4*k+5000)*(S.card+M)
  rw [add_mul] at ho
  nlinarith only [hi,ho,hm,Nat.zero_le (k*M),Nat.zero_le M,Nat.zero_le S.card]

lemma level_total {S : Finset Face} (k : ℕ) (h : S.Nonempty) :
    level S ≤ total k S := (level_stop k S).trans ((Nat.le_succ _).trans (budget_ge h _))

lemma card_weight {F : Finset Face} {b : Block} (h : sound F b) :
    (b.S.card:ℝ) ≤ weightSq F b.q := by
  calc
    _ = ∑ _ ∈ b.S, (1:ℝ) := by simp
    _ ≤ ∑ f ∈ b.S, sq (lat (b.q f)) := sum_le_sum fun f hf => lattice_gap (h.2.2.2 f hf)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg h.2.1 fun _ _ _ => sq_nonneg' _

lemma terminal_bounds {F : Finset Face} {u : ℝ} {k : ℕ} {b : Block} (h : terminal F u k b)
    {A : ℝ} (ha : ↑(4*k+5000:ℕ) ≤ A) (hl : localLoss ≤ A) :
    (total k b.S:ℝ) ≤ A * (weightSq F b.q + count k b) ∧
    |b.K| ≤ Real.exp (A * total k b.S - (u-A) * weightSq F b.q) := by
  have hw := card_weight h.1
  have hh : (0:ℝ) ≤ weightSq F b.q := (Nat.cast_nonneg _).trans hw
  have ht : 2704 ≤ A := (by exact_mod_cast (show 2704 ≤ 4*k+5000 by omega) :
    (2704:ℝ) ≤ ↑(4*k+5000:ℕ)).trans ha
  constructor
  · apply (Nat.cast_le.mpr (count_tests b.S k)).trans
    rw [Nat.cast_mul,Nat.cast_add (b.S.card)]
    exact mul_le_mul ha (add_le_add_left hw _) (by positivity) (by linarith)
  · apply h.2.1.trans
    apply Real.exp_le_exp.mpr
    have hf : (b.fee:ℝ) ≤ 1352*(total k b.S:ℝ) := by exact_mod_cast h.2.2.2.2
    linarith only [hf,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) (total k b.S)),
      mul_le_mul_of_nonneg_right hl hh]

end Orientation.Joint

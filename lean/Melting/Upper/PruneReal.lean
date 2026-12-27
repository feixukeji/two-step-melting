import Melting.Upper.PruneBounds

/-! Identification on the real axis and an exponentially small truncation
error, uniform over all further deletions. -/
noncomputable section
open Finset Real Melting.Tree
open scoped Classical ComplexConjugate
namespace Melting.Upper.Prune
variable {P X : Type} [DecidableEq X] [DecidableEq P] {A : Polymer P X}
  {w : P → ℝ} (h : Sparse A) (hw : ∀ i, |w i| ≤ A.bound i)

def complexify (w : P → ℝ) := fun i => (w i:ℂ)

omit [DecidableEq P] [DecidableEq X] in
lemma valid_real (hw : ∀ i, |w i| ≤ A.bound i) : valid A (complexify w) := by
  intro i
  simpa [complexify] using hw i

variable (id : P → ℕ)
include h hw

lemma exact_tail (D : Finset P) (i : P) :
    |log (A.Z w D) - log (A.Z w (A.away D i))| ≤ A.size i :=
  ((Polymer.deletion hw h.sites D (h.small D)).2 _ (filter_subset _ _)).trans (h.sum i D)

lemma ratio_eq {D : Finset P} {i : P} (hi : i ∉ D) :
    (logRatio A w D i:ℂ) = step (complexify w) i
      ((log (A.Z w D) - log (A.Z w (A.away D i)):ℝ):ℂ) := by
  have hp (D : Finset P) := (Polymer.deletion hw h.sites D (h.small D)).1
  have he : 1 + w i * exp (-(log (A.Z w D) - log (A.Z w (A.away D i)))) =
      A.Z w (insert i D) / A.Z w D := by
    rw [neg_sub,exp_sub,exp_log (hp _),exp_log (hp _),Polymer.Z_insert _ _ _ _ hi]
    field_simp [(hp D).ne']
  have hh := congrArg Complex.ofReal he
  rw [Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_exp,
    Complex.ofReal_neg] at hh
  rw [step,complexify,hh,← Complex.ofReal_log (div_nonneg (hp _).le (hp _).le),
    log_div (hp _).ne' (hp _).ne']
  rfl

lemma exact_size {D : Finset P} {i : P} (hi : i ∉ D) :
    ‖(logRatio A w D i:ℂ)‖ ≤ A.budget 3 i := by
  rw [ratio_eq h hw hi]
  exact step_size h (valid_real hw) i (by rw [Complex.norm_real,Real.norm_eq_abs]; exact exact_tail h hw _ _)

theorem term_error (hid : Function.Injective id) (k : ℕ) (D : Finset P) (i : P)
    (hi : i ∉ D) :
    ‖term A id (complexify w) k D i - (logRatio A w D i:ℂ)‖ ≤
      A.budget 8 i * exp (-(k:ℝ)) := by
  induction k using Nat.strong_induction_on generalizing D i with
  | h k ih =>
    rw [term_eq]
    split
    next hk =>
      rw [ratio_eq h hw hi]
      apply (step_lip h (valid_real hw) i (tail_size id h (valid_real hw) _ D i)
        (by rw [Complex.norm_real,Real.norm_eq_abs]; exact exact_tail h hw D i)).trans
      apply le_trans _ (propagated hk)
      apply mul_le_mul_of_nonneg_left _ (A.budget_nonneg _ _)
      rw [← log_away A id hid,Complex.ofReal_sum]
      exact sum_diff h i D _ _ fun j hj => ih _ (Nat.sub_lt ((A.pos i).trans hk) (A.pos i))
        _ _ (not_rest A id hj)
    next hk =>
      rw [zero_sub,norm_neg]
      exact (exact_size h hw hi).trans (skipped (lt_of_not_ge hk))

theorem term_real (k : ℕ) (D : Finset P) (i : P) :
    conj (term A id (complexify w) k D i) = term A id (complexify w) k D i := by
  induction k using Nat.strong_induction_on generalizing D i with
  | h k ih =>
    rw [term_eq]
    split
    next hk =>
      let u := complexify w i * Complex.exp (-tailSum A id (complexify w) (k-A.size i) D i)
      have hh : conj u = u := by
        unfold u tailSum
        rw [map_mul,← Complex.exp_conj,map_neg,map_sum]
        simp only [ih _ (Nat.sub_lt ((A.pos i).trans hk) (A.pos i)),complexify,Complex.conj_ofReal]
      have hb := small_argument h (valid_real hw) i (tail_size id h (valid_real hw) (k-A.size i) D i)
      have hz : ‖u‖ ≤ 1/2 := hb.1.trans hb.2
      have hr : 1+u = (((1+u).re:ℝ):ℂ) := (Complex.conj_eq_iff_re.mp (by simp [hh])).symm
      have hp : 0 ≤ (1+u).re := by
        rw [Complex.add_re,Complex.one_re]
        linarith [(abs_le.mp ((Complex.abs_re_le_norm u).trans hz)).1]
      change conj (Complex.log (1+u)) = Complex.log (1+u)
      conv_lhs => rw [hr,← Complex.ofReal_log hp,Complex.conj_ofReal]
      conv_rhs => rw [hr,← Complex.ofReal_log hp]
    · exact map_zero _

def partialLog (A : Polymer P X) (id : P → ℕ) (w : P → ℂ) (k : ℕ) (D : Finset P) :=
  ∑ i ∈ D, term A id w k (earlier id D i) i

lemma partial_error (hid : Function.Injective id) (k : ℕ) (D : Finset P) :
    ‖partialLog A id (complexify w) k D - (log (A.Z w D):ℂ)‖ ≤
      (∑ i ∈ D, A.budget 8 i)*exp (-(k:ℝ)) := by
  rw [partialLog,← log_total A id hid,Complex.ofReal_sum,← sum_sub_distrib,sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
    term_error h hw id hid k _ i (by simp [earlier]))

end Melting.Upper.Prune

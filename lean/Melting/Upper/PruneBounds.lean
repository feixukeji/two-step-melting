import Melting.Upper.Prune

/-! Uniform size and propagation estimates for the deleted-polymer ratios. -/
noncomputable section
open Finset Real Melting.Tree
open scoped Classical
namespace Melting.Upper.Prune
set_option linter.unusedSectionVars false

variable {P X : Type} [DecidableEq X] [DecidableEq P] (A : Polymer P X)

structure Sparse (A : Polymer P X) : Prop where
  small : ∀ D, A.Small D (1/8)
  sites : ∀ i, (A.sites i).Nonempty

def step (w : P → ℂ) (i : P) (z : ℂ) := Complex.log (1+w i*Complex.exp (-z))
def valid (A : Polymer P X) (w : P → ℂ) := ∀ i, ‖w i‖ ≤ A.bound i

variable {A} {w : P → ℂ}

lemma Sparse.sum (h : Sparse A) (i : P) (D : Finset P) :
    (∑ j ∈ links A D i, A.budget 8 j) ≤ A.size i := by
  have ht := (h.small D).sum_touch i (T := A.budget 8) (fun _ => le_rfl)
  have he : links A D i = D.filter (fun j => ¬Disjoint (A.sites i) (A.sites j)) := by
    ext j; simp [links,Polymer.away]; tauto
  rw [he,sum_filter]
  simp only [ite_not]
  have hc : ((A.sites i).card:ℝ) ≤ 2*A.size i := by exact_mod_cast A.card i
  linarith only [ht,hc,Nat.cast_nonneg (α := ℝ) (A.size i)]

lemma Sparse.edge (h : Sparse A) (i : P) : A.budget 8 i ≤ 1/8 := by
  obtain ⟨x,hx⟩ := h.sites i
  exact (single_le_sum (f := A.budget 8) (fun _ _ => A.budget_nonneg _ _)
    (show i ∈ A.atSite {i} x from mem_filter.mpr ⟨mem_singleton_self _,hx⟩)).trans
      ((h.small {i}).2.2 x)

lemma small_argument (h : Sparse A) (hw : valid A w) (i : P) {z : ℂ} (hz : ‖z‖ ≤ A.size i) :
    ‖w i * Complex.exp (-z)‖ ≤ A.budget 1 i ∧ A.budget 1 i ≤ 1/2 := by
  refine ⟨?_,(A.budget_mono (by norm_num : (1:ℝ)≤8) _).trans
    ((h.edge i).trans (by norm_num))⟩
  rw [norm_mul,Complex.norm_exp,Polymer.budget,one_mul]
  apply mul_le_mul (hw i) _ (exp_nonneg _) (A.nonneg _)
  exact exp_monotone ((Complex.re_le_norm _).trans (by simpa))

lemma step_size (h : Sparse A) (hw : valid A w) (i : P) {z : ℂ} (hz : ‖z‖ ≤ A.size i) :
    ‖step w i z‖ ≤ A.budget 3 i := by
  obtain ⟨h1,h2⟩ := small_argument h hw i hz
  apply (Complex.norm_log_one_add_half_le_self (h1.trans h2)).trans
  apply (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 3/2)).trans
  have hn : (1:ℝ) ≤ A.size i := by exact_mod_cast A.pos i
  have he : (3:ℝ)/2 ≤ exp (2*A.size i) := by linarith [add_one_le_exp (2*A.size i)]
  rw [Polymer.budget,Polymer.budget,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (A.nonneg _)
  exact (mul_le_mul_of_nonneg_right he (exp_nonneg _)).trans_eq (by rw [← exp_add]; ring_nf)

lemma step_lip (h : Sparse A) (hw : valid A w) (i : P) {z u : ℂ}
    (hz : ‖z‖ ≤ A.size i) (hu : ‖u‖ ≤ A.size i) :
    ‖step w i z - step w i u‖ ≤ A.budget 3 i * ‖z-u‖ := by
  have h1 := small_argument h hw i hz
  have h2 := small_argument h hw i hu
  apply (log_lip (h1.1.trans h1.2) (h2.1.trans h2.2)).trans
  have he := exp_lip (show ‖-z‖ ≤ A.size i by simpa) (show ‖-u‖ ≤ A.size i by simpa)
  rw [neg_sub_neg,norm_sub_rev u z] at he
  rw [← mul_sub,norm_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (hw i) he (norm_nonneg _) (A.nonneg i))
    (by norm_num : (0:ℝ) ≤ 2)).trans
  have hn : (1:ℝ) ≤ A.size i := by exact_mod_cast A.pos i
  have he' : (2:ℝ) ≤ exp (2*A.size i) := by linarith [add_one_le_exp (2*A.size i)]
  apply (mul_le_mul_of_nonneg_right he' (by have := A.nonneg i; positivity :
    0 ≤ A.bound i*(exp (A.size i)*‖z-u‖))).trans
  rw [Polymer.budget,show (3:ℝ)*A.size i=2*A.size i + A.size i by ring,exp_add]
  exact le_of_eq (by ring)

lemma sum_bound (h : Sparse A) (i : P) (D : Finset P) (f : P → ℂ)
    (hf : ∀ j ∈ links A D i, ‖f j‖ ≤ A.budget 8 j) : ‖∑ j ∈ links A D i, f j‖ ≤ A.size i :=
  (norm_sum_le _ _).trans ((sum_le_sum hf).trans (h.sum i D))

variable (id : P → ℕ)

theorem term_size (h : Sparse A) (hw : valid A w) (k : ℕ) (D : Finset P) (i : P) :
    ‖term A id w k D i‖ ≤ A.budget 3 i := by
  induction k using Nat.strong_induction_on generalizing D i with
  | h k ih =>
    rw [term_eq]
    split
    next hk =>
      apply step_size h hw i
      exact sum_bound h i D _ fun j _ =>
        (ih (k-A.size i) (Nat.sub_lt ((A.pos i).trans hk) (A.pos i)) _ _).trans
          (A.budget_mono (by norm_num) j)
    · rw [norm_zero]; exact A.budget_nonneg _ _

lemma tail_size (h : Sparse A) (hw : valid A w) (k : ℕ) (D : Finset P) (i : P) :
    ‖tailSum A id w k D i‖ ≤ A.size i :=
  sum_bound h i D _ fun j _ => (term_size id h hw k _ j).trans (A.budget_mono (by norm_num) j)

lemma skipped {k : ℕ} {i : P} (hk : k < A.size i) :
    A.budget 3 i ≤ A.budget 8 i * exp (-(k:ℝ)) := by
  rw [Polymer.budget,Polymer.budget,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (A.nonneg _)
  apply exp_le_exp.mpr
  have hi : (k:ℝ) < A.size i := by exact_mod_cast hk
  linarith [Nat.cast_nonneg (α := ℝ) k]

lemma propagated {k : ℕ} {i : P} (hk : A.size i ≤ k) :
    A.budget 3 i * ((A.size i:ℝ)*exp (-((k-A.size i:ℕ):ℝ))) ≤
      A.budget 8 i * exp (-(k:ℝ)) := by
  rw [Nat.cast_sub hk,Polymer.budget,Polymer.budget,mul_assoc (A.bound i),mul_assoc (A.bound i)]
  apply mul_le_mul_of_nonneg_left _ (A.nonneg _)
  rw [mul_left_comm,← exp_add,← exp_add]
  have he : (A.size i:ℝ) ≤ exp (4*A.size i) := by
    linarith [add_one_le_exp (4*A.size i),Nat.cast_nonneg (α := ℝ) (A.size i)]
  exact (mul_le_mul_of_nonneg_right he (exp_nonneg _)).trans_eq (by rw [← exp_add]; ring_nf)

lemma sum_diff (h : Sparse A) (i : P) (D : Finset P) (f g : P → ℂ) {k : ℕ}
    (hf : ∀ j ∈ links A D i, ‖f j - g j‖ ≤ A.budget 8 j * exp (-(k:ℝ))) :
    ‖(∑ j ∈ links A D i, f j) - ∑ j ∈ links A D i, g j‖ ≤
      A.size i * exp (-(k:ℝ)) := by
  rw [← sum_sub_distrib]
  apply ((norm_sum_le _ _).trans (sum_le_sum hf)).trans
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (h.sum _ _) (exp_nonneg _)

theorem consecutive (h : Sparse A) (hw : valid A w) (k : ℕ) (D : Finset P) (i : P) :
    ‖term A id w (k+1) D i - term A id w k D i‖ ≤ A.budget 8 i * exp (-(k:ℝ)) := by
  induction k using Nat.strong_induction_on generalizing D i with
  | h k ih =>
    rcases le_or_gt (A.size i) k with hk|hk
    · rw [term_eq,term_eq A id w k,ite_eq_left (hk.trans (Nat.le_succ k)),ite_eq_left hk,
        Nat.succ_sub hk]
      apply (step_lip h hw i (tail_size id h hw _ D i) (tail_size id h hw _ D i)).trans
      apply le_trans _ (propagated hk)
      apply mul_le_mul_of_nonneg_left _ (A.budget_nonneg _ _)
      exact sum_diff h i D _ _ (fun j _ =>
        ih _ (Nat.sub_lt ((A.pos i).trans hk) (A.pos i)) _ j)
    · rw [term_eq A id w k,ite_eq_right hk.not_ge,sub_zero]
      exact (term_size id h hw _ _ _).trans (skipped hk)

end Melting.Upper.Prune

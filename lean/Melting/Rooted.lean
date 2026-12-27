import Melting.Tree

/-! The rooted tree majorant, uniform in the alphabet and height cutoffs. -/
noncomputable section
open Finset Real
namespace Melting.Tree
variable {P X : Type} [DecidableEq X]

structure Polymer (P X : Type) where
  sites : P → Finset X
  size : P → ℕ
  bound : P → ℝ
  nonneg : ∀ i, 0 ≤ bound i
  pos : ∀ i, 1 ≤ size i
  card : ∀ i, (sites i).card ≤ 2 * size i

namespace Polymer
variable (A : Polymer P X)

def touch (i j : P) := ¬ Disjoint (A.sites i) (A.sites j)
def atSite (D : Finset P) (x : X) := D.filter fun i => x ∈ A.sites i
def budget (t : ℝ) (i : P) := A.bound i * exp (t * A.size i)
def Small (D : Finset P) (ρ : ℝ) :=
  0 ≤ ρ ∧ ρ ≤ 1/8 ∧ ∀ x, (∑ i ∈ A.atSite D x, A.budget 8 i) ≤ ρ

lemma budget_nonneg (t : ℝ) (i : P) : 0 ≤ A.budget t i := mul_nonneg (A.nonneg i) (exp_nonneg _)

lemma budget_mono {s t : ℝ} (hst : s ≤ t) (i : P) : A.budget s i ≤ A.budget t i :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg _))) (A.nonneg _)

variable {A} {D B : Finset P} {ρ : ℝ}

lemma Small.subset (h : A.Small D ρ) (hB : B ⊆ D) : A.Small B ρ := by
  refine ⟨h.1,h.2.1,fun x => le_trans ?_ (h.2.2 x)⟩
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hB)
    (fun _ _ _ => A.budget_nonneg _ _)

lemma Small.sum_touch (h : A.Small D ρ) (i : P) {T : P → ℝ}
    (hu : ∀ j, T j ≤ A.budget 8 j) :
    (∑ j ∈ D, if Disjoint (A.sites i) (A.sites j) then 0 else T j) ≤
      (A.sites i).card * ρ := by
  calc
    _ ≤ ∑ j ∈ D, ∑ x ∈ A.sites i, if x ∈ A.sites j then A.budget 8 j else 0 := by
      apply sum_le_sum
      intro j _
      have hn (x : X) (_ : x ∈ A.sites i) :
          0 ≤ if x ∈ A.sites j then A.budget 8 j else 0 := by
        split; exact A.budget_nonneg _ _; exact le_rfl
      split
      · exact sum_nonneg hn
      next hd =>
        obtain ⟨x,hx,hj⟩ := not_disjoint_iff.mp hd
        exact (hu j).trans (by simpa only [ite_eq_left hj] using single_le_sum hn hx)
    _ = ∑ x ∈ A.sites i, ∑ j ∈ A.atSite D x, A.budget 8 j := by
      rw [sum_comm]; simp only [atSite,sum_filter]
    _ ≤ ∑ _ ∈ A.sites i, ρ := sum_le_sum fun x _ => h.2.2 x
    _ = _ := by simp

variable (A)

def rooted (D : Finset P) : ℕ → P → ℝ
  | 0, i => A.budget 4 i
  | n+1, i => A.budget 4 i * exp (∑ j ∈ D,
      if Disjoint (A.sites i) (A.sites j) then 0 else rooted D n j)

lemma rooted_nonneg (D : Finset P) (n : ℕ) (i : P) : 0 ≤ A.rooted D n i := by
  cases n
  · exact A.budget_nonneg _ _
  · rw [rooted]
    exact mul_nonneg (A.budget_nonneg _ _) (exp_nonneg _)

theorem rooted_bound (h : A.Small D ρ) (n : ℕ) (i : P) :
    A.rooted D n i ≤ A.budget 5 i := by
  induction n generalizing i with
  | zero => exact A.budget_mono (by norm_num : (4:ℝ) ≤ 5) _
  | succ n ih =>
    rw [rooted,budget,budget,mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (A.nonneg _)
    apply exp_le_exp.mpr
    have hs := h.sum_touch i (T := A.rooted D n) (fun j => (ih j).trans
      (A.budget_mono (by norm_num : (5:ℝ) ≤ 8) j))
    have hc : ((A.sites i).card : ℝ) ≤ 2 * A.size i := by exact_mod_cast A.card i
    linarith only [hs,hc,mul_le_mul_of_nonneg_left h.2.1
      (Nat.cast_nonneg (α := ℝ) (A.sites i).card),Nat.cast_nonneg (α := ℝ) (A.size i)]

theorem atSite_bound (h : A.Small D ρ) (n : ℕ) (x : X) :
    (∑ i ∈ A.atSite D x, A.rooted D n i) ≤ ρ :=
  (sum_le_sum fun i _ => (A.rooted_bound h n i).trans
    (A.budget_mono (by norm_num : (5:ℝ) ≤ 8) i)).trans (h.2.2 x)

theorem all_heights (h : A.Small D ρ) (x : X) :
    (⨆ n : ℕ, ∑ i ∈ A.atSite D x, A.rooted D n i) ≤ ρ :=
  ciSup_le fun n => A.atSite_bound h n x

end Polymer
end Melting.Tree

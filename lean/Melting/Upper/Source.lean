import Melting.Deletion
import Mathlib.Analysis.Complex.Exponential

/-! The source component estimate in §4.4 after summing the other components.
Only the real deletion theorem of §3 is needed here. -/
noncomputable section
open Melting.Tree Finset Real
namespace Melting.Upper

variable {P X : Type} [DecidableEq X] [DecidableEq P] {A : Polymer P X}
  {ρ : ℝ} {w : P → ℝ} {D : Finset P}

theorem source_component (hw : ∀ i, |w i| ≤ A.bound i) (hs : ∀ i, (A.sites i).Nonempty)
    (hd : A.Small D ρ) (x : X) (v : P → ℂ) (hv : ∀ i, ‖v i‖ ≤ A.bound i)
    (r : ℝ) (hr : ∀ i ∈ A.atSite D x, v i ≠ 0 → r ≤ A.size i) :
    ‖∑ i ∈ A.atSite D x, v i * (A.Z w (A.away D i) : ℂ)‖ ≤
      ρ * exp (-7*r) * A.Z w D := by
  have hz := (Polymer.deletion hw hs D hd).1
  have ht (i : P) (hi : i ∈ A.atSite D x) :
      ‖v i * (A.Z w (A.away D i) : ℂ)‖ ≤ A.budget 8 i * exp (-7*r) * A.Z w D := by
    have hb := A.budget_nonneg 8 i
    by_cases h0 : v i = 0
    · rw [h0,zero_mul,norm_zero]
      positivity
    obtain ⟨_,hp,hl⟩ := Polymer.delete_sites hw hs D hd (A.sites i)
    change 0 < A.Z w (A.away D i) at hp
    have he : log (A.Z w (A.away D i)) ≤ A.size i + log (A.Z w D) := by
      have hcard : ((A.sites i).card:ℝ) ≤ 2*A.size i := by exact_mod_cast A.card i
      change |log (A.Z w D) - log (A.Z w (A.away D i))| ≤ _ at hl
      linarith only [(abs_le.mp hl).1,hcard,
        mul_le_mul_of_nonneg_left hd.2.1 (Nat.cast_nonneg (α := ℝ) (A.sites i).card),
        Nat.cast_nonneg (α := ℝ) (A.size i)]
    have he' := exp_le_exp.mpr he
    rw [exp_log hp,exp_add,exp_log hz] at he'
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    apply (mul_le_mul (hv i) he' hp.le (A.nonneg i)).trans
    rw [← mul_assoc,Polymer.budget,mul_assoc (A.bound i) _ (exp (-7*r)),← exp_add]
    apply mul_le_mul_of_nonneg_right _ hz.le
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [hr i hi h0])) (A.nonneg i)
  apply ((norm_sum_le _ _).trans (sum_le_sum ht)).trans
  rw [← sum_mul,← sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hd.2.2 x)
    (exp_nonneg _)) hz.le

end Melting.Upper

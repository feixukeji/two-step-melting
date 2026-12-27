import Orientation.Geometry
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Tree-graph bound by deletion and contraction. The vertices can be the
labels of a list, including repeated occurrences of the same polymer. -/
noncomputable section
open Finset Real
namespace Melting.Tree
open scoped Classical

variable {I E : Type} [DecidableEq E] (u v : E → I)

def diff (c : I → ℝ) (e : E) := c (v e) - c (u e)
def Connected (S : Finset E) :=
  ∀ c, (∀ e ∈ S, diff u v c e = 0) → ∀ i j, c i = c j
/-- A forest is characterized by solvability for every choice of increments. -/
def Forest (S : Finset E) :=
  ∀ w : E → ℝ, ∃ c, ∀ e ∈ S, diff u v c e = w e
def SpanningTree (S : Finset E) := Connected u v S ∧ Forest u v S

lemma forest_extend {S : Finset E} (hs : Forest u v S) (e : E)
    (h : ∃ c, (∀ i ∈ S, diff u v c i = 0) ∧ diff u v c e ≠ 0) :
    Forest u v (insert e S) := by
  obtain ⟨c,hc,he⟩ := h
  intro w
  obtain ⟨d,hd⟩ := hs w
  let a := (w e - diff u v d e) / diff u v c e
  have ht (i) : diff u v (d + a • c) i = diff u v d i + a * diff u v c i := by
    simp [diff]; ring
  refine ⟨d + a • c,?_⟩
  intro i hi; rw [ht]
  rcases mem_insert.mp hi with rfl|hi
  · unfold a; rw [div_mul_cancel₀ _ he]; ring
  · rw [hc i hi,hd i hi,mul_zero,add_zero]

def alt (S D : Finset E) : ℝ :=
  ∑ A ∈ D.powerset, if Connected u v (S ∪ A) then (-1:ℝ)^A.card else 0
def trees (S D : Finset E) : ℝ :=
  ∑ A ∈ D.powerset, if SpanningTree u v (S ∪ A) then (1:ℝ) else 0

lemma alt_step (S D : Finset E) (e : E) (he : e ∉ D) :
    alt u v S (insert e D) = alt u v S D - alt u v (insert e S) D := by
  unfold alt
  rw [sum_powerset_insert he,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl ?_
  intro A hA
  rw [card_insert_of_notMem (fun h => he (mem_powerset.mp hA h)),
    union_insert,insert_union,pow_succ]
  split <;> ring

lemma trees_step (S D : Finset E) (e : E) (he : e ∉ D) :
    trees u v S (insert e D) = trees u v S D + trees u v (insert e S) D := by
  unfold trees
  rw [sum_powerset_insert he]
  simp only [union_insert,insert_union]

lemma alt_bound (S D : Finset E) (hs : Forest u v S) :
    |alt u v S D| ≤ trees u v S D := by
  induction D using Finset.induction_on generalizing S with
  | empty =>
    by_cases h : Connected u v S <;> simp [alt,trees,SpanningTree,hs,h]
  | @insert e D he ih =>
    rw [alt_step u v S D e he]
    by_cases h : ∃ c, (∀ i ∈ S, diff u v c i = 0) ∧ diff u v c e ≠ 0
    · rw [trees_step u v S D e he]
      exact (abs_sub _ _).trans (add_le_add (ih S hs) (ih _ (forest_extend u v hs e h)))
    · have h₀ (A : Finset E) : Connected u v (insert e S ∪ A) ↔ Connected u v (S ∪ A) := by
        rw [insert_union]
        constructor
        · intro hc c ht
          apply hc c
          intro i hi
          rcases mem_insert.mp hi with rfl|hi
          · exact by_contra fun hne => h ⟨c,fun j hj => ht j (mem_union_left _ hj),hne⟩
          · exact ht i hi
        · exact fun hc c ht => hc c fun i hi => ht i (mem_insert_of_mem hi)
      have heq : alt u v (insert e S) D = alt u v S D := by simp only [alt,h₀]
      rw [heq,sub_self,abs_zero]
      unfold trees; apply sum_nonneg; intros; split <;> norm_num

theorem tree_graph (D : Finset E) :
    |∑ A ∈ D.powerset, if Connected u v A then (-1:ℝ)^A.card else 0| ≤
      ((D.powerset.filter (SpanningTree u v)).card : ℝ) := by
  have hf : Forest u v ∅ := fun w => ⟨0,by simp⟩
  simpa [alt,trees,← sum_filter] using alt_bound u v ∅ D hf

end Melting.Tree

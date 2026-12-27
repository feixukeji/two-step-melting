import Melting.Upper.PruneReal
import Melting.Upper.CauchyLine

/-! Analyticity and locality of the finite deletion expansion. -/
noncomputable section
open Finset Real Melting.Tree Metric
open scoped Classical ComplexConjugate
namespace Melting.Upper.Prune
variable {P X : Type} [DecidableEq X] [DecidableEq P]
  {A : Polymer P X} (id : P → ℕ)

theorem term_holo (h : Sparse A) {s : Set ℂ} {w : ℂ → P → ℂ}
    (hw : ∀ z ∈ s, valid A (w z)) (hd : ∀ i, DifferentiableOn ℂ (fun z => w z i) s)
    (k : ℕ) (D : Finset P) (i : P) :
    DifferentiableOn ℂ (fun z => term A id (w z) k D i) s := by
  induction k using Nat.strong_induction_on generalizing D i with
  | h k ih =>
    by_cases hk : A.size i ≤ k
    · simp_rw [term_eq A id _ k D i,ite_eq_left hk]
      have he : DifferentiableOn ℂ (fun z => tailSum A id (w z) (k-A.size i) D i) s := by
        unfold tailSum
        exact DifferentiableOn.fun_sum fun _ _ =>
          ih _ (Nat.sub_lt ((A.pos i).trans hk) (A.pos i)) _ _
      apply ((differentiableOn_const _).add ((hd i).mul he.neg.cexp)).clog
      intro z hz
      have hb := small_argument h (hw z hz) i (tail_size id h (hw z hz) (k-A.size i) D i)
      exact right_half (hb.1.trans hb.2)
    · simp_rw [term_eq A id _ k D i,ite_eq_right hk]
      exact differentiableOn_const _

theorem term_depends {A : Polymer P X} (dist : X → X → ℕ)
    (triangle : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (diam : ∀ i, ∀ x ∈ A.sites i, ∀ y ∈ A.sites i, dist x y ≤ A.size i)
    (w v : P → ℂ) (k : ℕ) (D : Finset P) (i : P)
    (x : X) (hx : x ∈ A.sites i)
    (hw : ∀ j, (∀ y ∈ A.sites j, dist x y ≤ k) → w j = v j) :
    term A id w k D i = term A id v k D i := by
  induction k using Nat.strong_induction_on generalizing D i x with
  | h k ih =>
    rw [term_eq,term_eq A id v]
    split
    next hk =>
      have he : tailSum A id w (k-A.size i) D i = tailSum A id v (k-A.size i) D i := by
        apply sum_congr rfl
        intro j hj
        obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp (linked A hj)
        apply ih _ (Nat.sub_lt ((A.pos i).trans hk) (A.pos i)) _ _ y hy'
        intro a ha
        apply hw
        intro z hz
        have ht := triangle x y z
        have hd := diam i x hx y hy
        have hb := ha z hz
        omega
      rw [he,hw i (fun y hy => (diam i x hx y hy).trans hk)]
    · rfl

variable (A : Polymer P X)
def piece (w : P → ℂ) (D : Finset P) (i : P) (j : ℕ) :=
  term A id w (j+1) (earlier id D i) i - term A id w j (earlier id D i) i

lemma sum_pieces (w : P → ℂ) (D : Finset P) (k : ℕ) :
    ∑ j ∈ range k, ∑ i ∈ D, piece id A w D i j = partialLog A id w k D := by
  rw [sum_comm,partialLog]
  apply sum_congr rfl
  intro i _
  unfold piece
  rw [sum_range_sub (fun j => term A id w j (earlier id D i) i)]
  have h0 : term A id w 0 (earlier id D i) i = 0 := by
    rw [term_eq,ite_eq_right (Nat.not_le.mpr (A.pos _))]
  rw [h0,sub_zero]

end Melting.Upper.Prune

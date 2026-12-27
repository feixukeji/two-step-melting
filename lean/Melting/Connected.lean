import Melting.Envelope

/-! Removal of the finite-alphabet cutoff. All bounds are over the ordered
lists themselves, including repeated labels, and are stable under deletion. -/
noncomputable section
open Finset Function Real
open scoped Classical
namespace Melting.Tree.Polymer

variable {P X : Type} [DecidableEq X] (A : Polymer P X)
def restrict (S : Finset P) : Polymer (↥S) X where
  sites i := A.sites i.val
  size i := A.size i.val
  bound i := A.bound i.val
  nonneg i := A.nonneg i.val
  pos i := A.pos i.val
  card i := A.card i.val

variable {A} {ρ : ℝ}

lemma small_restrict {D : Finset P} (h : A.Small D ρ) :
    (A.restrict D).Small univ ρ := by
  refine ⟨h.1,h.2.1,fun x => ?_⟩
  have he := h.2.2 x
  rw [atSite,sum_filter,← sum_attach] at he
  rw [atSite,sum_filter,univ_eq_attach]
  exact he

variable (A) (x : X)

def termBound (n : ℕ) (z : Fin (n+1) → P) : ℝ := A.envelope x z / (n+1).factorial
def listTotal (n : ℕ) := ∑' z, A.termBound x n z

lemma term_nonneg (n : ℕ) (z : Fin (n+1) → P) : 0 ≤ A.termBound x n z :=
  div_nonneg (A.envelope_nonneg _ _) (by positivity)

variable {A}
lemma finite_list (h : ∀ D, A.Small D ρ) (n : ℕ) (S : Finset (Fin (n+1) → P)) :
    (∑ z ∈ S, A.termBound x n z) ≤ (2*ρ/3)*(1/6:ℝ)^n := by
  let D := S.biUnion (fun z => univ.image z)
  let proj := fun z : Fin (n+1) → ↥D => (fun i => (z i).val)
  have hp : Injective proj := fun _ _ he => funext fun i => Subtype.ext (congrFun he i)
  have hs : S ⊆ univ.image proj := by
    intro z hz
    have he (i) : z i ∈ D :=
      mem_biUnion.mpr ⟨z,hz,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
    exact mem_image.mpr ⟨fun i => ⟨z i,he i⟩,mem_univ _,rfl⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => A.term_nonneg x n z)).trans
  rw [sum_image hp.injOn]
  have he : (∑ z, A.termBound x n (proj z)) = (A.restrict D).coefficient x n := by
    unfold coefficient; rw [Finset.sum_div]
    exact sum_congr rfl fun z _ => by
      unfold termBound envelope
      by_cases hm : A.marked x (proj z)
      · have hm' : (A.restrict D).marked x z := hm
        rw [ite_eq_left hm,ite_eq_left hm']; rfl
      · have hm' : ¬(A.restrict D).marked x z := hm
        rw [ite_eq_right hm,ite_eq_right hm']
  rw [he]
  exact coefficient_bound _ (small_restrict (h D)) n

theorem connected_envelope (h : ∀ D, A.Small D ρ) :
    (∀ n, Summable (A.termBound x n)) ∧ Summable (A.listTotal x) ∧
      (∑' n, A.listTotal x n) ≤ ρ := by
  have hi (n) := summable_of_sum_le (A.term_nonneg x n) (finite_list x h n)
  have hm (n) : A.listTotal x n ≤ (2*ρ/3)*(1/6:ℝ)^n :=
    (hi n).tsum_le_of_sum_le (finite_list x h n)
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/6)
    (by norm_num)).mul_left (2*ρ/3)
  have ht := Summable.of_nonneg_of_le (fun n => tsum_nonneg (A.term_nonneg x n)) hm hs
  refine ⟨hi,ht,(ht.tsum_le_tsum hm hs).trans ?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/6) (by norm_num)]
  linarith [(h ∅).1]

variable (A)
def ursell {n : ℕ} (z : Fin (n+1) → P) :=
  ∑ S ∈ (A.graph z).powerset, if Connected Prod.fst Prod.snd S then (-1:ℝ)^S.card else 0
def cluster {n : ℕ} (w : P → ℂ) (z : Fin (n+1) → P) : ℂ :=
  (A.ursell z : ℂ) * (∏ i, w (z i)) / ((n+1).factorial : ℂ)
def sizeSum {n : ℕ} (z : Fin (n+1) → P) := ∑ i, (A.size (z i) : ℝ)

lemma cluster_bound {n : ℕ} (z : Fin (n+1) → P) (w : P → ℂ)
    (hw : ∀ i, ‖w i‖ ≤ A.bound i) (hz : A.marked x z) :
    ‖A.cluster w z‖ * exp (4 * A.sizeSum z) ≤ A.termBound x n z := by
  have hu : |A.ursell z| ≤ (A.forestFamily z).card := tree_graph _ _ _
  have hp : ∏ i, ‖w (z i)‖ ≤ ∏ i, A.bound (z i) :=
    prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hw _)
  have he : A.listWeight z = (∏ i, A.bound (z i)) * exp (4*A.sizeSum z) := by
    simp [listWeight,budget,prod_mul_distrib,sizeSum,mul_sum,exp_sum]
  rw [termBound,envelope,ite_eq_left hz,he,cluster,norm_div,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,norm_prod,Complex.norm_natCast,div_mul_eq_mul_div,← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hu hp (prod_nonneg fun _ _ => norm_nonneg _) (by positivity))
    (exp_nonneg _)) (by positivity)

end Melting.Tree.Polymer

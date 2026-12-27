import Melting.TreeSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The ordered-list spanning-tree envelope of §3.3. -/
noncomputable section
open Function Real Finset
open scoped Classical
namespace Melting.Tree.Polymer
variable {I P X : Type} [LinearOrder I] [Fintype I] [DecidableEq X]
variable (A : Polymer P X) (x : X)

def graph (z : I → P) :=
  univ.filter fun e : I × I => e.1 < e.2 ∧ ¬ Disjoint (A.sites (z e.1)) (A.sites (z e.2))

def forestFamily (z : I → P) :=
  (A.graph z).powerset.filter (SpanningTree Prod.fst Prod.snd)

def marked (z : I → P) := ∃ r, x ∈ A.sites (z r)

def listWeight (z : I → P) := ∏ i, A.budget 4 (z i)

def envelope (z : I → P) :=
  if A.marked x z then (A.forestFamily z).card * A.listWeight z else 0

lemma envelope_nonneg (z : I → P) : 0 ≤ A.envelope x z := by
  unfold envelope; split
  · exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => A.budget_nonneg _ _)
  · exact le_rfl

lemma allowed_edge (z : I → P) (i j : I) (h : edge i j ∈ A.graph z) :
    ¬Disjoint (A.sites (z j)) (A.sites (z i)) := by
  have hn := (mem_filter.mp h).2.2
  rcases le_total i j with h|h
  · rw [disjoint_comm]; simpa [edge,min_eq_left h,max_eq_right h] using hn
  · simpa [edge,min_eq_right h,max_eq_left h] using hn

lemma envelope_bound [Fintype P] (z : I → P) :
    A.envelope x z ≤ ∑ r : I, ∑ f : I → I, if Grow f r univ then A.W x r f univ 0 z else 0 := by
  have hn (r : I) (f : I → I) :
      0 ≤ if Grow f r univ then A.W x r f univ 0 z else 0 := by
    split; exact A.W_nonneg _ _ _ _ _ _; exact le_rfl
  unfold envelope
  split
  next ht =>
    obtain ⟨r,hr⟩ := ht
    apply le_trans _ (single_le_sum (f := fun r : I => ∑ f : I → I,
      if Grow f r univ then A.W x r f univ 0 z else 0)
      (fun i _ => sum_nonneg fun j _ => hn i j) (mem_univ r))
    let R := univ.filter fun f : I → I => Grow f r univ ∧ skeleton r f univ ⊆ A.graph z
    have hs : A.forestFamily z ⊆ R.image (fun f => skeleton r f univ) := by
      intro D hd
      obtain ⟨hD,hc⟩ := mem_filter.mp hd
      have hd' := mem_powerset.mp hD
      obtain ⟨f,hg,hf⟩ := root_tree D r (fun e he => (mem_filter.mp (hd' he)).2.1) hc
      exact mem_image.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,hg,by rwa [hf]⟩,hf⟩
    have hw : 0 ≤ A.listWeight z := prod_nonneg fun _ _ => A.budget_nonneg _ _
    have hc : ((A.forestFamily z).card : ℝ) ≤ R.card :=
      Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)
    apply (mul_le_mul_of_nonneg_right hc hw).trans
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun f : I → I =>
      if Grow f r univ then A.W x r f univ 0 z else 0) (subset_univ R) (fun f _ _ => hn r f))
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro f hf
    obtain ⟨hg,hd⟩ := (mem_filter.mp hf).2
    rw [ite_eq_left hg]
    apply le_of_eq
    apply prod_congr rfl
    intro i _
    have hok : A.ok x r f z i := by
      unfold ok
      split
      next h => rwa [h]
      next h => exact A.allowed_edge z _ _ (hd (mem_image.mpr
        ⟨i,mem_erase.mpr ⟨h,mem_univ _⟩,rfl⟩))
    simp [node,hok]
  · exact sum_nonneg fun i _ => sum_nonneg fun f _ => hn i f

variable [Fintype P] {A} {ρ : ℝ}
theorem envelope_length (h : A.Small univ ρ) (I : Type) [LinearOrder I] [Fintype I] [Nonempty I] :
    ∑ z : I → P, A.envelope x z ≤
      (Fintype.card I : ℝ) * (ρ/6)^(Fintype.card I) *
        ((Fintype.card I).factorial * (4:ℝ)^(Fintype.card I)) := by
  have hp := h.1
  apply (sum_le_sum fun z _ => A.envelope_bound x z).trans
  rw [sum_comm]
  calc
    _ ≤ ∑ _r : I, (ρ/6)^(Fintype.card I) * ∑ f : I → I, mass univ f := by
      apply sum_le_sum
      intro r _
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro f _
      by_cases hg : Grow f r univ
      · simpa only [hg,ite_true] using fixed_tree x r f h hg
      · simp only [hg,ite_false,sum_const_zero]
        exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (parent_bound I) (by positivity)

def coefficient (A : Polymer P X) (x : X) (n : ℕ) :=
  (∑ z : Fin (n+1) → P, A.envelope x z) / ((n+1).factorial:ℝ)

theorem coefficient_bound (h : A.Small univ ρ) (n : ℕ) :
    A.coefficient x n ≤ (2*ρ/3)*(1/6:ℝ)^n := by
  have hp := h.1
  have hn : (n:ℝ)+1 ≤ 2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,Nat.cast_succ]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hu : (ρ/6)*4 ≤ 1/12 := by linarith [h.2.1]
  have ht := envelope_length x h (Fin (n+1))
  rw [Fintype.card_fin] at ht
  unfold coefficient
  rw [div_le_iff₀ (by positivity)]
  apply ht.trans
  rw [show ((n+1:ℕ):ℝ) = (n:ℝ)+1 by simp]
  calc
    _ = ((n:ℝ)+1)*((ρ/6)*4)^n*(2*ρ/3)*((n+1).factorial:ℝ) := by
      rw [mul_pow,pow_succ,pow_succ]; ring
    _ ≤ 2^n*(1/12:ℝ)^n*(2*ρ/3)*((n+1).factorial:ℝ) := by
      gcongr
    _ = _ := by rw [← mul_pow,show (2:ℝ)*(1/12)=1/6 by norm_num]; ring

theorem envelope_sum (h : A.Small univ ρ) :
    Summable (A.coefficient x) ∧ ∑' n, A.coefficient x n ≤ ρ := by
  have ht := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/6)
    (by norm_num)).mul_left (2*ρ/3)
  have hs : Summable (A.coefficient x) := Summable.of_nonneg_of_le
    (fun n => div_nonneg (sum_nonneg fun z _ => A.envelope_nonneg x z) (by positivity))
    (coefficient_bound x h) ht
  refine ⟨hs,(hs.tsum_le_tsum (coefficient_bound x h) ht).trans ?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/6) (by norm_num)]
  linarith [h.1]

end Melting.Tree.Polymer

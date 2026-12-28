import Melting.FlowEstimate

/-! Control the expected number of occupied edges in components touching
a prescribed boundary. There is no volume loss in the deletion estimate. -/
noncomputable section
open Orientation Finset Real Melting.Hot
namespace Melting.Fine.Strain
open scoped Classical

abbrev Edges := Finset Edge
def cluster (e : Edge) (A : Edges) := (Hot.select {e} A).choose
def touched (D A : Edges) := D.biUnion fun e => cluster e A

lemma touched_part (D A : Edges) : IsPart D A (touched D A) := by
  have h (e) : IsPart {e} A (cluster e A) := (Hot.select {e} A).choose_spec.1
  refine ⟨?_,fun e he hd => mem_biUnion.mpr ⟨e,hd,(h e).2.1 e he (mem_singleton_self _)⟩,?_⟩
  · intro i hi
    obtain ⟨e,_,he⟩ := mem_biUnion.mp hi
    exact (h e).1 he
  · intro i hi j hj hij
    obtain ⟨e,he,hj⟩ := mem_biUnion.mp hj
    exact mem_biUnion.mpr ⟨e,he,(h e).2.2 _ hi _ hj hij⟩

def Rare (E : Edges) (W : Edges → ℝ) : Prop :=
  (∀ A, 0 ≤ W A) ∧ ∀ A S, S ⊆ A → A ⊆ E →
    W A ≤ (1/65536:ℝ)^S.card * W (A \ S)

variable {E : Edges} {W : Edges → ℝ}

lemma cluster_moment (h : Rare E W) (e : Edge) (f : ℕ → ℝ)
    (hn : ∀ n, 0 ≤ f n) (hf : ∀ n, f n ≤ 2^n) :
    (∑ A ∈ E.powerset, f (cluster e A).card * W A) ≤
      12 * ∑ A ∈ E.powerset, W A := by
  let I := E.powerset.image (cluster e)
  have hi : (∑ S ∈ I, (1/32768:ℝ)^S.card) ≤ 12 := by
    have hh := rooted_sum (D := {e}) (c := 1/32768) (by norm_num) le_rfl I (r := 0) (by
      intro S hS
      obtain ⟨A,_,rfl⟩ := mem_image.mp hS
      exact ⟨(Hot.select {e} A).choose_spec.2,Nat.cast_nonneg _⟩)
    norm_num at hh
    exact hh
  have ht : (E.powerset : Set Edges).MapsTo (cluster e) I :=
    fun _ he => mem_image_of_mem _ he
  rw [← sum_fiberwise_of_maps_to ht]
  apply le_trans _ (mul_le_mul_of_nonneg_right hi (sum_nonneg fun _ _ => h.1 _))
  rw [sum_mul]
  apply sum_le_sum
  intro S _
  let J := E.powerset.filter fun A => cluster e A = S
  have hs (A) (ha : A ∈ J) : S ⊆ A := by
    rw [← (mem_filter.mp ha).2]
    exact (Hot.select {e} A).choose_spec.1.1
  have hj : J.image (fun A => A \ S) ⊆ E.powerset := by
    intro B hB
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
    exact mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp (mem_filter.mp hA).1))
  have hinj : (J : Set Edges).InjOn (fun A => A \ S) := by
    intro A ha B hb heq
    simpa only [sdiff_union_of_subset (hs A ha),sdiff_union_of_subset (hs B hb)] using
      congrArg (fun X => X ∪ S) heq
  have hu : (∑ A ∈ J, W (A \ S)) ≤ ∑ A ∈ E.powerset, W A := by
    simpa only [sum_image hinj] using
      sum_le_sum_of_subset_of_nonneg hj (f := W) (fun _ _ _ => h.1 _)
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro A hA
  rw [(mem_filter.mp hA).2]
  refine (mul_le_mul_of_nonneg_left (h.2 A S (hs A hA) (mem_powerset.mp (mem_filter.mp hA).1))
    (hn _)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (h.1 _)
  exact (mul_le_mul_of_nonneg_right (hf S.card) (by positivity : 0 ≤ (1/65536:ℝ)^S.card)).trans_eq
    (by rw [← mul_pow]; norm_num)

private lemma cluster_mean (h : Rare E W) (e : Edge) :
    (∑ A ∈ E.powerset, (cluster e A).card * W A) ≤
      12 * ∑ A ∈ E.powerset, W A :=
  cluster_moment h e Nat.cast (fun _ => Nat.cast_nonneg _)
    (fun n => by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)

theorem touched_mean (h : Rare E W) (D : Edges) :
    (∑ A ∈ E.powerset, (touched D A).card * W A) ≤
      D.card * (12 * ∑ A ∈ E.powerset, W A) := by
  calc
    _ ≤ ∑ A ∈ E.powerset, ∑ e ∈ D, (cluster e A).card * W A := by
      refine sum_le_sum fun A _ => ?_
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (h.1 _)
      exact_mod_cast card_biUnion_le (s := D) (t := fun e => cluster e A)
    _ ≤ _ := by
      rw [sum_comm]
      simpa using sum_le_sum (s := D) (fun e _ => cluster_mean h e)

end Melting.Fine.Strain

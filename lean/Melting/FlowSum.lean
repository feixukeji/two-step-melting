import Melting.Components
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Removing a prescribed source component. Finite partial sums suffice
even when the frequency alphabet is countably infinite. -/
noncomputable section
open Orientation Finset Real
namespace Melting.Hot
open scoped Classical
set_option linter.unusedSectionVars false

variable {J : Type} [Zero J] [DecidableEq J]

def off (B : Finset Edge) (z : Edge → J) (e : Edge) := if e ∈ B then 0 else z e

lemma split_inj (B : Finset Edge) : Function.Injective
    (fun z : Edge → J => ((fun e : B => z e),off B z)) := by
  intro z y h
  funext e
  by_cases he : e ∈ B
  · exact congrFun (congrArg Prod.fst h) ⟨e,he⟩
  · have hh : off B z e = off B y e := congrFun (congrArg Prod.snd h) e
    simpa [off,he] using hh

lemma split_sum (I : Finset (Edge → J)) (B : Finset Edge)
    (w : Edge → J → ℝ) (d : (Edge → J) → ℝ)
    (hw : ∀ e z, 0 ≤ w e z) (hd : ∀ z, 0 ≤ d z) :
    (∑ z ∈ I, (∏ e ∈ B, w e (z e)) * d (off B z)) ≤
      (∏ e ∈ B, ∑ u ∈ I.image (fun z => z e), w e u) * ∑ y ∈ I.image (off B), d y := by
  classical
  let T := fun e : B => I.image (fun z => z e)
  let W := fun a : (↥B → J) => ∏ e : B, w e (a e)
  let p := fun z : Edge → J => ((fun e : B => z e),off B z)
  let f := fun q : (↥B → J) × (Edge → J) => W q.1 * d q.2
  have h (z) : f (p z) = (∏ e ∈ B, w e (z e)) * d (off B z) := by
    dsimp [f,W,p]; rw [← prod_attach B (fun e => w e (z e))]
  have hs : I.image p ⊆ (Fintype.piFinset T) ×ˢ I.image (off B) := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun e =>
      mem_image.mpr ⟨z,hz,rfl⟩),mem_image.mpr ⟨z,hz,rfl⟩⟩
  have ht := sum_le_sum_of_subset_of_nonneg (f := f) hs (fun q _ _ =>
    mul_nonneg (prod_nonneg (fun _ _ => hw _ _)) (hd _))
  rw [sum_image (show Function.Injective p from split_inj B).injOn, sum_product] at ht
  simp_rw [h] at ht
  have he : (∏ e ∈ B, ∑ u ∈ I.image (fun z => z e), w e u) =
      ∑ z ∈ Fintype.piFinset T, W z := by
    rw [← prod_attach B,← univ_eq_attach]
    exact prod_univ_sum T (fun i => w i)
  rw [he,sum_mul]
  simpa only [f,← mul_sum] using ht

structure Current (J : Type) [Zero J] (Λ : Region) where
  marked : Finset Edge
  subset : marked ⊆ edges Λ
  vec : J → V
  scalar : J → ℝ
  vzero : vec 0 = 0
  szero : scalar 0 = 0
  bare : Edge → J → ℝ
  shifted : Edge → J → ℝ
  bare_zero : ∀ e, bare e 0 = 1
  same : ∀ e, e ∉ marked → ∀ l, shifted e l = bare e l
  nonneg : ∀ e l, 0 ≤ bare e l
  shift_nonneg : ∀ e l, 0 ≤ shifted e l

namespace Current
variable {Λ : Region} (A : Current J Λ)

def cost (z : Edge → J) := ∏ e ∈ edges Λ, A.bare e (z e)
def weight (z : Edge → J) := ∏ e ∈ edges Λ, A.shifted e (z e)
def support (z : Edge → J) := (edges Λ).filter fun e => e ∈ A.marked ∨ z e ≠ 0

def allowed (x y : T) (k : V) (a : ℝ) (z : Edge → J) :=
  (∀ e, e ∉ edges Λ → z e = 0) ∧
  Balance Λ (edges Λ) x y k a (A.vec ∘ z) (A.scalar ∘ z)

def Denom (Z : ℝ) :=
  0 < Z ∧ ∀ I : Finset (Edge → J), (∀ z ∈ I, A.allowed 0 0 0 0 z) → (∑ z ∈ I, A.cost z) ≤ Z

def Small (c K : ℝ) :=
  0 ≤ c ∧ 1 ≤ K ∧ ∀ e, ∀ D : Finset J, (e ∉ A.marked → 0 ∉ D) →
    (∑ l ∈ D, A.shifted e l) ≤ c * (if e ∈ A.marked then K else 1)

lemma source {x y : T} {k : V} {a δ : ℝ} (hd : Valid δ) (hb : Bulk δ Λ x y)
    (hne : k ≠ 0 ∨ a ≠ 0) {z : Edge → J} (hz : A.allowed x y k a z) :
    ∃ B ⊆ A.support z, A.marked ⊆ B ∧ Rooted neighbors (roots x y A.marked) B ∧
      δ*radius x y ≤ B.card ∧ A.allowed 0 0 0 0 (off B z) := by
  have hm : A.marked ⊆ A.support z :=
    fun e he => mem_filter.mpr ⟨A.subset he,.inl he⟩
  have hs : A.support z ⊆ edges Λ := filter_subset _ _
  have hi (e) (he : e ∈ edges Λ) (hn : e ∉ A.support z) : z e = 0 :=
    by_contra fun h => hn (mem_filter.mpr ⟨he,.inr h⟩)
  have ha : Balance Λ (A.support z) x y k a (A.vec ∘ z) (A.scalar ∘ z) := by
    intro v t hv ht
    rw [sum_subset hs (fun e he hn => by simp [work,hi e he hn,A.vzero,A.szero,dot])]
    exact hz.2 v t hv ht
  obtain ⟨B,hB,hM,hR,hδ,ho⟩ := source_part ha hne hd hb hm
  refine ⟨B,hB,hM,hR,hδ,fun e he => by simp [off,hz.1 e he],?_⟩
  intro v t hv ht
  have hc := ho v t hv ht
  have he : (∑ e ∈ edges Λ, work (A.vec ∘ off B z) (A.scalar ∘ off B z) v t e) =
      ∑ e ∈ A.support z \ B, work (A.vec ∘ z) (A.scalar ∘ z) v t e := by
    rw [← sum_subset (show A.support z \ B ⊆ edges Λ from sdiff_subset.trans hs) (by
      intro e he hn
      by_cases hm : e ∈ B
      · simp [work,off,hm,A.vzero,A.szero,dot]
      · have h' := hi e he (fun h => hn (mem_sdiff.mpr ⟨h,hm⟩))
        simp [work,off,h',A.vzero,A.szero,dot])]
    apply sum_congr rfl
    intro e he
    simp [work,off,(mem_sdiff.mp he).2]
  rw [he]
  simpa [dot] using hc

lemma remove (z : Edge → J) (B : Finset Edge) (hb : B ⊆ edges Λ) (hm : A.marked ⊆ B) :
    A.weight z = (∏ e ∈ B, A.shifted e (z e)) * A.cost (off B z) := by
  unfold weight cost
  rw [← prod_sdiff hb,← prod_sdiff hb (f := fun e => A.bare e (off B z e)),
    prod_eq_one (s := B) (f := fun e => A.bare e (off B z e)) (by
      intro e he; simp [off,he,A.bare_zero]),mul_one,mul_comm]
  congr 1
  refine prod_congr rfl ?_
  intro e he
  have hn := (mem_sdiff.mp he).2
  rw [A.same e (fun h => hn (hm h)),off,ite_eq_right hn]

lemma source_sum {c K Z : ℝ} (hs : A.Small c K) (hd : A.Denom Z)
    (I : Finset (Edge → J)) (B : Finset Edge) (hb : B ⊆ edges Λ) (hm : A.marked ⊆ B)
    (hi : ∀ z ∈ I, B ⊆ A.support z ∧ A.allowed 0 0 0 0 (off B z)) :
    (∑ z ∈ I, A.weight z) ≤ c^B.card * K^A.marked.card * Z := by
  classical
  simp_rw [fun z => A.remove z B hb hm]
  apply le_trans (split_sum I B A.shifted A.cost A.shift_nonneg
    (fun z => prod_nonneg fun _ _ => A.nonneg _ _))
  refine mul_le_mul ?_ (hd.2 _ ?_) (sum_nonneg (fun z _ =>
    prod_nonneg fun _ _ => A.nonneg _ _)) (mul_nonneg (pow_nonneg hs.1 _)
      (pow_nonneg (by linarith [hs.2.1]) _))
  · have heq : B.filter (fun e => e ∈ A.marked) = A.marked := by
      ext e; simp only [mem_filter]; exact and_iff_right_of_imp fun he => hm he
    have h : c^B.card * K^A.marked.card = ∏ e ∈ B, c * (if e ∈ A.marked then K else 1) := by
      rw [prod_mul_distrib,prod_const,← prod_filter,heq,prod_const]
    rw [h]
    apply prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => A.shift_nonneg _ _)
    intro e he
    apply hs.2.2
    intro hn h₀
    obtain ⟨z,hz,hze⟩ := mem_image.mp h₀
    exact ((mem_filter.mp ((hi z hz).1 he)).2.resolve_left hn) hze
  · intro r hr
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
    exact (hi z hz).2

end Current
end Melting.Hot

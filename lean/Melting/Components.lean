import Melting.HotFlow
import Melting.SupportCount

noncomputable section
open Orientation Finset
namespace Melting.Hot

def IsPart (D A B : Finset Edge) :=
  B ⊆ A ∧ (∀ e ∈ A, e ∈ D → e ∈ B) ∧ ∀ e ∈ A, ∀ f ∈ B, e ∈ neighbors f → e ∈ B

lemma neighbor_symm {e f : Edge} (h : e ∈ neighbors f) : f ∈ neighbors e := by
  simp only [neighbors,mem_union,star_end] at *
  grind

/-- Select the smallest union of whole components covering the marks. -/
theorem select (D A : Finset Edge) : ∃ B, IsPart D A B ∧ Rooted neighbors D B := by
  classical
  let R := A.powerset.filter (IsPart D A)
  have hr : A ∈ R := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
    Subset.refl _,fun _ he _ => he,fun _ he _ _ _ => he⟩
  obtain ⟨B,hb,hm⟩ := exists_min_image R Finset.card ⟨A,hr⟩
  obtain ⟨ht,hD,hA⟩ := (mem_filter.mp hb).2
  refine ⟨B,⟨ht,hD,hA⟩,?_⟩
  intro S hS hs
  by_contra! hn
  have hi : IsPart D A (B \ S) := by
    refine ⟨sdiff_subset.trans ht,fun e he hd => mem_sdiff.mpr
      ⟨hD _ he hd,fun h => hn.1 e h hd⟩,?_⟩
    intro e he f hf h
    obtain ⟨hfb,hfs⟩ := mem_sdiff.mp hf
    exact mem_sdiff.mpr ⟨hA _ he _ hfb h,fun h' => hn.2 e h' f hfb hfs h⟩
  obtain ⟨e,he⟩ := hs
  have he' : B \ S ⊂ B := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hS he))).2 he⟩
  exact (card_lt_card he').not_ge (hm _ (mem_filter.mpr ⟨mem_powerset.mpr hi.1,hi⟩))

def roots (x y : T) (M : Finset Edge) := starEdges x ∪ starEdges y ∪ M
def inside (x y : T) (B : Finset Edge) : Set T :=
  {z | z = x ∨ z = y ∨ ∃ e ∈ B, e ∈ starEdges z}

variable {Λ : Region} {A B M : Finset Edge} {x y : T} {k : V} {a : ℝ}
  {j : Edge → V} {m : Edge → ℝ}

lemma separate (h : IsPart (roots x y M) A B) {e : Edge} (he : e ∈ A)
    (z : T) (hz : e ∈ starEdges z) : z ∈ inside x y B ↔ e ∈ B := by
  constructor
  · rintro (rfl|rfl|⟨f,hf,hfz⟩)
    · exact h.2.1 e he (mem_union_left _ (mem_union_left _ hz))
    · exact h.2.1 e he (mem_union_left _ (mem_union_right _ hz))
    · apply h.2.2 e he f hf
      rcases (star_end _ _).mp hfz with rfl|rfl
      · exact mem_union_left _ hz
      · exact mem_union_right _ hz
  · exact fun hb => .inr (.inr ⟨e,hb,hz⟩)

lemma split_balance (h : IsPart (roots x y M) A B)
    (hb : Balance Λ A x y k a j m) :
    Balance Λ B x y k a j m ∧ Balance Λ (A \ B) x y 0 0 j m := by
  classical
  have hh : Balance Λ B x y k a j m := by
    intro v t hv ht
    let I := inside x y B
    have hi := hb (I.indicator v) (I.indicator t)
      (fun z hz => by simp [Set.indicator,hv z hz]) (fun z hz => by simp [Set.indicator,ht z hz])
    have he (e) (he : e ∈ A) : work j m (I.indicator v) (I.indicator t) e =
        if e ∈ B then work j m v t e else 0 := by
      have h₁ : tail e ∈ I ↔ e ∈ B := separate h he _ ((star_end _ _).mpr (.inl rfl))
      have h₂ : head e ∈ I ↔ e ∈ B := separate h he _ ((star_end _ _).mpr (.inr rfl))
      by_cases hbe : e ∈ B <;> simp [work,d,Set.indicator,h₁,h₂,hbe,dot]
    have hxy : x ∈ I := .inl rfl
    have hyx : y ∈ I := .inr (.inl rfl)
    have heq : (A.filter fun e => e ∈ B) = B := by
      ext e; simp only [mem_filter]; exact and_iff_right_of_imp fun hb => h.1 hb
    rw [sum_congr rfl he,← sum_filter,heq] at hi
    simpa only [Set.indicator_of_mem hxy,Set.indicator_of_mem hyx] using hi
  refine ⟨hh,?_⟩
  intro v t hv ht
  have ht' := hb v t hv ht
  rw [← sum_sdiff h.1] at ht'
  simp only [dot,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero]
  linarith only [ht',hh v t hv ht]

theorem source_part (hb : Balance Λ A x y k a j m)
    (hne : k ≠ 0 ∨ a ≠ 0) {δ : ℝ} (hd : Valid δ) (hxy : Bulk δ Λ x y)
    (hm : M ⊆ A) :
    ∃ B ⊆ A, M ⊆ B ∧ Rooted neighbors (roots x y M) B ∧ δ * radius x y ≤ B.card ∧
      Balance Λ (A \ B) x y 0 0 j m := by
  obtain ⟨B,hB,hr⟩ := select (roots x y M) A
  obtain ⟨h₁,h₂⟩ := split_balance hB hb
  exact ⟨B,hB.1,fun e he => hB.2.1 e (hm he) (mem_union_right _ he),hr,
    reach_size hd hxy (balanced_reaches h₁ hne),h₂⟩

end Melting.Hot

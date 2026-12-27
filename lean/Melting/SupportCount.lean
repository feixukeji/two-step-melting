import Melting.Gauge

/-! Bounded-degree exploration of the components meeting a marked set.
One bit per queried edge. The exponential base is intentionally loose. -/
noncomputable section
open Orientation Finset
namespace Melting.Hot
variable {I : Type} [DecidableEq I] (N : I → Finset I)

def Rooted (D S : Finset I) :=
  ∀ A ⊆ S, A.Nonempty → (∃ e ∈ A, e ∈ D) ∨ ∃ e ∈ A, ∃ f ∈ S, f ∉ A ∧ e ∈ N f

lemma skip {D S : Finset I} (h : Rooted N D S) {e : I} (he : e ∉ S) :
    Rooted N (D.erase e) S := by
  intro A ha hn
  rcases h A ha hn with ⟨i,hi,ht⟩|ht
  · exact .inl ⟨i,hi,mem_erase.mpr ⟨fun heq => he (heq ▸ ha hi),ht⟩⟩
  · exact .inr ht

lemma accept_edge {D S : Finset I} (h : Rooted N D S) (e : I) :
    Rooted N (D.erase e ∪ N e) (S.erase e) := by
  intro A ha hn
  rcases h A (ha.trans (erase_subset _ _)) hn with ⟨i,hi,ht⟩|⟨i,hi,f,hf,hne,ht⟩
  · exact .inl ⟨i,hi,mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp (ha hi)).1,ht⟩)⟩
  · by_cases he : f = e
    · exact .inl ⟨i,hi,mem_union_right _ (he ▸ ht)⟩
    · exact .inr ⟨i,hi,f,mem_erase.mpr ⟨he,hf⟩,hne,ht⟩

lemma search (hN : ∀ i, (N i).card ≤ 12) (k : ℕ) (D : Finset I) (n : ℕ)
    (hk : D.card + 12*n ≤ k) :
    ∃ R : Finset (Finset I), R.card ≤ 2^k ∧ ∀ S : Finset I, S.card ≤ n → Rooted N D S → S ∈ R := by
  have base (D : Finset I) (n k : ℕ) (he : D = ∅ ∨ n = 0) :
      ∃ R : Finset (Finset I), R.card ≤ 2^k ∧ ∀ S : Finset I, S.card ≤ n → Rooted N D S → S ∈ R := by
    refine ⟨{∅},by simpa using (one_le_pow₀ (by norm_num : (1:ℕ) ≤ 2) (n := k)),?_⟩
    intro S hs hr
    rw [mem_singleton]
    by_contra h
    rcases he with rfl|rfl
    · have ht := hr S (Subset.refl _) (nonempty_iff_ne_empty.mpr h)
      simp at ht
      obtain ⟨_,_,_,hf,hn,_⟩ := ht; exact hn hf
    · simp [h] at hs
  induction k generalizing D n with
  | zero => exact base D n 0 (.inr (by omega))
  | succ k ih =>
    rcases D.eq_empty_or_nonempty with hd|⟨e,he⟩
    · exact base D n _ (.inl hd)
    by_cases hn : n = 0
    · exact base D n _ (.inr hn)
    have hd := card_erase_add_one he
    obtain ⟨R,hR,hr⟩ := ih (D.erase e) n (by omega)
    obtain ⟨T,hT,ht⟩ := ih (D.erase e ∪ N e) (n-1)
      (by have := card_union_le (D.erase e) (N e); have := hN e; omega)
    refine ⟨R ∪ T.image (insert e),?_,?_⟩
    · apply (card_union_le _ _).trans
      rw [pow_succ,mul_two]
      exact Nat.add_le_add hR (card_image_le.trans hT)
    · intro S hs hg
      by_cases h : e ∈ S
      · have hc := card_erase_add_one h
        exact mem_union_right _ (mem_image.mpr ⟨S.erase e,ht _ (by omega) (accept_edge N hg e),insert_erase h⟩)
      · exact mem_union_left _ (hr _ hs (skip N hg h))

def neighbors (e : Edge) := starEdges (tail e) ∪ starEdges (head e)
def Marked (x y : T) := Rooted neighbors (starEdges x ∪ starEdges y)

lemma count_marked (x y : T) (n : ℕ) (R : Finset (Finset Edge))
    (h : ∀ S ∈ R, S.card = n ∧ Marked x y S) :
    R.card ≤ 4096 * 4096^n := by
  have hs (x y : T) : (starEdges x ∪ starEdges y).card ≤ 12 := by
    apply (card_union_le _ _).trans
    rw [star_size,star_size]
  obtain ⟨B,hB,hb⟩ := search neighbors (fun _ => hs _ _) (12+12*n)
    (starEdges x ∪ starEdges y) n (Nat.add_le_add_right (hs _ _) _)
  have he : R ⊆ B := fun S hm => hb S (h _ hm).1.le (h _ hm).2
  exact (card_le_card he).trans (hB.trans_eq (by rw [pow_add,pow_mul]; norm_num))

lemma count_with_marks (D : Finset Edge) (n : ℕ) (R : Finset (Finset Edge))
    (h : ∀ S ∈ R, S.card = n ∧ Rooted neighbors D S) :
    R.card ≤ 2^D.card * 4096^n := by
  have hs (e : Edge) : (neighbors e).card ≤ 12 :=
    (card_union_le _ _).trans (by rw [star_size,star_size])
  obtain ⟨B,hB,hb⟩ := search neighbors hs (D.card+12*n) D n le_rfl
  exact (card_le_card (show R ⊆ B from fun S hm => hb S (h _ hm).1.le (h _ hm).2)).trans
    (hB.trans_eq (by rw [pow_add,pow_mul]; norm_num))

end Melting.Hot

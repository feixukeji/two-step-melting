import Melting.FlowEstimate

/-! An edge component is isolated in the occupied set and rooted at
each of its edges. Deleting it leaves every other component unchanged. -/
noncomputable section
open Orientation Finset Real Melting.Hot
namespace Melting.Fine.Upper
open scoped Classical

abbrev SetE := Finset Edge
abbrev Flow := Edge → T
def occupied (E : SetE) (j : Flow) := E.filter fun e => j e ≠ 0
def Connected (A : SetE) := A.Nonempty ∧ ∀ e ∈ A, Rooted neighbors {e} A
def parts (E : SetE) := E.powerset.filter Connected
def Closed (S A : SetE) := ∀ e ∈ S, ∀ f ∈ A, e ∈ neighbors f → e ∈ A
def Piece (S A : SetE) := Connected A ∧ A ⊆ S ∧ Closed S A

variable {E S A B : SetE} {j : Flow}

lemma part_mem {A E : SetE} : A ∈ parts E ↔ A ⊆ E ∧ Connected A := by simp [parts]

lemma Piece.meet (h : Piece S A) (_hb : B ⊆ S) (hc : Closed S B)
    {e} (he : e ∈ A) (he' : e ∈ B) : A ⊆ B := by
  by_contra hn
  obtain ⟨f,hf,hn⟩ := not_subset.mp hn
  rcases h.1.2 _ he (A \ B) sdiff_subset ⟨f,mem_sdiff.mpr ⟨hf,hn⟩⟩ with
    ⟨i,hi,hie⟩|⟨i,hi,k,hk,hk',hik⟩
  · rw [mem_singleton.mp hie] at hi
    exact (mem_sdiff.mp hi).2 he'
  · exact (mem_sdiff.mp hi).2 (hc i (h.2.1 (mem_sdiff.mp hi).1) k
      (by_contra fun h => hk' (mem_sdiff.mpr ⟨hk,h⟩)) hik)

lemma Piece.eq (h : Piece S A) (g : Piece S B) {e} (he : e ∈ A) (he' : e ∈ B) :
    A = B := Subset.antisymm (h.meet g.2.1 g.2.2 he he') (g.meet h.2.1 h.2.2 he' he)

lemma piece_exists {e} (he : e ∈ S) : ∃ A, Piece S A ∧ e ∈ A := by
  obtain ⟨A,hA,hr⟩ := Hot.select {e} S
  have heA := hA.2.1 e he (mem_singleton_self _)
  refine ⟨A,⟨⟨⟨e,heA⟩,?_⟩,hA.1,hA.2.2⟩,heA⟩
  intro i hi D hd hn
  by_cases h : i ∈ D
  · exact .inl ⟨i,h,mem_singleton_self _⟩
  rcases hr D hd hn with ⟨k,hk,hke⟩|h'
  · have heD : e ∈ D := mem_singleton.mp hke ▸ hk
    rcases hr (A \ D) sdiff_subset ⟨i,mem_sdiff.mpr ⟨hi,h⟩⟩ with
      ⟨a,ha,hae⟩|⟨a,ha,b,hb,hb',hab⟩
    · rw [mem_singleton.mp hae] at ha
      exact False.elim ((mem_sdiff.mp ha).2 heD)
    · exact .inr ⟨b,by_contra fun h => hb' (mem_sdiff.mpr ⟨hb,h⟩),
        a,(mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2,neighbor_symm hab⟩
  · exact .inr h'

lemma Piece.remove (h : Piece S A) (hn : B ≠ A) :
    Piece (S \ A) B ↔ Piece S B := by
  constructor
  · rintro ⟨hb,hs,hc⟩
    refine ⟨hb,hs.trans sdiff_subset,fun e he f hf hef => hc _ (mem_sdiff.mpr ⟨he,?_⟩) _ hf hef⟩
    exact fun ha => (mem_sdiff.mp (hs hf)).2
      (h.2.2 f (mem_sdiff.mp (hs hf)).1 e ha (neighbor_symm hef))
  · intro g
    exact ⟨g.1,fun e he => mem_sdiff.mpr ⟨g.2.1 he,fun ha => hn (g.eq h he ha)⟩,
      fun e he => g.2.2 _ (mem_sdiff.mp he).1⟩

def flip (A : SetE) (j : Flow) : Flow := fun e => if e ∈ A then -j e else j e
lemma flip_flip (A : SetE) (j : Flow) : flip A (flip A j) = j := by
  funext e; by_cases he : e ∈ A <;> simp [flip,he]
lemma occ_flip (E A : SetE) (j : Flow) : occupied E (flip A j) = occupied E j := by
  ext e
  rw [occupied,occupied,mem_filter,mem_filter]
  by_cases he : e ∈ A <;> simp [flip,he]
lemma occ_off (E A : SetE) (j : Flow) : occupied E (off A j) = occupied E j \ A := by
  ext e; by_cases he : e ∈ A <;> simp [occupied,off,he]

def active (E : SetE) (L : Edge → T → ℝ) (D : Finset SetE) (j : Flow) :=
  ∑ A ∈ D, if Piece (occupied E j) A then ∑ e ∈ A, L e (j e) else 0

variable {D : Finset SetE} {L : Edge → T → ℝ}
lemma active_full (hL : ∀ e, L e 0 = 0) (E : SetE) (j : Flow) :
    active E L (parts E) j = ∑ e ∈ E, L e (j e) := by
  let S := occupied E j
  have hs : S ⊆ E := filter_subset _ _
  unfold active
  rw [← sum_filter]
  let I := (parts E).filter (Piece S)
  have he : I.biUnion id = S := by
    ext e; constructor
    · intro h
      obtain ⟨A,hA,ha⟩ := mem_biUnion.mp h
      exact (mem_filter.mp hA).2.2.1 ha
    · intro h
      obtain ⟨A,hA,ha⟩ := piece_exists h
      exact mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨part_mem.mpr ⟨hA.2.1.trans hs,hA.1⟩,hA⟩,ha⟩
  have hd : (I : Set SetE).PairwiseDisjoint id := by
    intro A ha B hb hn
    exact disjoint_left.mpr fun _ he he' =>
      hn ((mem_filter.mp ha).2.eq (mem_filter.mp hb).2 he he')
  change (∑ a ∈ I, ∑ e ∈ id a, L e (j e)) = _
  rw [← sum_biUnion (f := fun e => L e (j e)) hd,he]
  exact sum_subset hs (fun e he hn => by
    have hz : j e = 0 := by_contra fun h => hn (mem_filter.mpr ⟨he,h⟩)
    rw [hz,hL])

lemma active_off (h : Piece (occupied E j) A) (ha : A ∉ D) :
    active E L D j = active E L D (off A j) := by
  apply sum_congr rfl
  intro B hB
  have hn : B ≠ A := by rintro rfl; contradiction
  rw [occ_off,h.remove hn]
  split
  next g =>
    apply sum_congr rfl
    intro e he
    rw [off,ite_eq_right (show e ∉ A from fun hh => hn (g.eq h he hh))]
  · rfl

lemma active_flip (h : Piece (occupied E j) A) (ha : A ∉ D) :
    active E L D (flip A j) = active E L D j := by
  rw [active_off (show Piece (occupied E (flip A j)) A by rwa [occ_flip]) ha,active_off h ha]
  congr 1
  funext e; by_cases he : e ∈ A <;> simp [off,flip,he]

lemma active_skip (h : Piece (occupied E j) A) (ha : A ∉ D) :
    active E L (insert A D) (off A j) = active E L D j := by
  rw [active_off h ha]
  have hn : ¬ Piece (occupied E (off A j)) A := by
    rw [occ_off]
    obtain ⟨e,he⟩ := h.1.1
    exact fun g => (mem_sdiff.mp (g.2.1 he)).2 he
  simp [active,ha,hn]

end Melting.Fine.Upper

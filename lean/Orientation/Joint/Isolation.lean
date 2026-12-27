import Orientation.Joint.Scales

/-! Connectivity and the isolated-subset rule are invariants of a move. -/
noncomputable section
open Finset
open scoped Classical
namespace Orientation.Joint

def linked (j : ℕ) (S : Finset Face) :=
  ∀ E : Finset Face, (∀ f ∈ S, ∀ g ∈ S, sep f g ≤ 2^j → (f ∈ E ↔ g ∈ E)) →
    ∀ f ∈ S, ∀ g ∈ S, f ∈ E ↔ g ∈ E

variable {F S T E : Finset Face} {i j k : ℕ} {b c d : Block}

lemma linked.mono (h : linked i S) (hle : i ≤ j) : linked j S :=
  fun E hh => h E fun f hf g hg he => hh f hf g hg
    (he.trans (Nat.pow_le_pow_right (by decide) hle))

lemma linked.union (hs : linked j S) (ht : linked j T) (hn : near j S T) :
    linked j (S ∪ T) := by
  obtain ⟨x,hx,y,hy,he⟩ := hn
  intro E h f hf g hg
  have h₁ := hs E fun u hu v hv => h u (mem_union_left _ hu) v (mem_union_left _ hv)
  have h₂ := ht E fun u hu v hv => h u (mem_union_right _ hu) v (mem_union_right _ hv)
  have hp := h x (mem_union_left _ hx) y (mem_union_right _ hy) he
  have hx' (z : Face) (hz : z ∈ S ∪ T) : z ∈ E ↔ x ∈ E := by
    rcases mem_union.mp hz with h'|h'
    · exact h₁ _ h' x hx
    · exact (h₂ _ h' y hy).trans hp.symm
  exact (hx' _ hf).trans (hx' _ hg).symm

lemma linked.cut (h : linked j S) (hne : E.Nonempty) (hs : E ⊆ S) (hp : E ≠ S) :
    near j E (S \ E) := by
  obtain ⟨x,hx⟩ := hne
  by_contra hn
  have hh : ∀ f ∈ S, ∀ g ∈ S, sep f g ≤ 2^j → (f ∈ E ↔ g ∈ E) := by
    intro f hf g hg hfg
    exact ⟨fun he => by_contra fun hg' => hn ⟨f,he,g,mem_sdiff.mpr ⟨hg,hg'⟩,hfg⟩,
      fun he => by_contra fun hf' => hn ⟨g,he,f,mem_sdiff.mpr ⟨hf,hf'⟩,(sep_comm g f).le.trans hfg⟩⟩
  exact hp (Subset.antisymm hs (fun y hy => (h E hh _ (hs hx) _ hy).mp hx))

lemma live.earlier (h : live F k j b) (hij : i ≤ j) : live F k i b :=
  h.imp_right fun h' => hij.trans h'

lemma sound.sum (hs : sound F b) : ∑ f ∈ b.S, b.q f = ∑ f ∈ F, b.q f :=
  sum_subset hs.2.1 fun f _ hf => hs.2.2.1 f hf

private lemma side_cut (hb : sound F b) (hl : live F k j b) (hi : isolated k b)
    (he : E.Nonempty) (hs : E ⊆ b.S) (hn : ∑ f ∈ E, b.q f = 0)
    (hj : stop k E < j) (hu : b.S ⊆ S) : near (stop k E) E (S \ E) := by
  by_cases hh : E = b.S
  · subst E
    exact False.elim ((hl.resolve_right hj.not_ge) (hb.sum.symm.trans hn))
  exact (hi E he hs hh hn).mono le_rfl Subset.rfl (sdiff_subset_sdiff hu Subset.rfl)

lemma join_isolated (hb : sound F b) (hc : sound F c) (hd : Disjoint b.S c.S)
    (hl : live F k j b) (hr : live F k j c) (hi : isolated k b) (hi' : isolated k c)
    (hb' : linked j b.S) (hc' : linked j c.S) (hn : near j b.S c.S)
    (hprev : ∀ i, i < j → ¬near i b.S c.S) (ε : Bool) :
    isolated k (b.join c ε) := by
  intro E he hs hp hq
  change E ⊆ b.S ∪ c.S at hs
  change near _ E ((b.S ∪ c.S) \ E)
  by_cases ht : j ≤ stop k E
  · exact ((hb'.union hc' hn).cut he hs hp).mono ht Subset.rfl Subset.rfl
  have hj := lt_of_not_ge ht
  by_cases h₁ : E ⊆ b.S
  · apply side_cut hb hl hi he h₁ _ hj subset_union_left
    refine (sum_congr rfl (g := (b.join c ε).q) ?_).trans hq
    intro f hf
    have hz := hc.2.2.1 _ (disjoint_left.mp hd (h₁ hf))
    cases ε <;> simp [Block.join,hz]
  have h₂ : E ⊆ c.S := by
    obtain ⟨x,hx,hx'⟩ := not_subset.mp h₁
    have hx'' := (mem_union.mp (hs hx)).resolve_left hx'
    intro y hy
    apply (mem_union.mp (hs hy)).resolve_left
    intro hy'
    exact hprev _ hj ⟨y,hy',x,hx'',(fits_level E _ hy _ hx).trans
      (Nat.pow_le_pow_right (by decide) (level_stop _ _))⟩
  apply side_cut hc hr hi' he h₂ _ hj subset_union_right
  have hz (f : Face) (hf : f ∈ E) : b.q f = 0 := hb.2.2.1 _ (disjoint_right.mp hd (h₂ hf))
  cases ε
  · rw [← neg_eq_zero,← sum_neg_distrib]
    refine (sum_congr rfl (g := (b.join c false).q) ?_).trans hq
    exact fun f hf => by simp [Block.join,hz f hf]
  · refine (sum_congr rfl (g := (b.join c true).q) ?_).trans hq
    exact fun f hf => by simp [Block.join,hz f hf]

end Orientation.Joint

import Orientation.Joint.Isolation

/-! Maximum packings and a discrete area argument. -/
noncomputable section
open Finset
open scoped Classical
namespace Orientation.Joint

def spaced (r : ℕ) (P : Finset Face) := ∀ f ∈ P, ∀ g ∈ P, f ≠ g → r < sep f g

private lemma max_exists (S : Finset Face) (j : ℕ) :
    ∃ P : Finset Face, P ⊆ S ∧ spaced (2^j) P ∧
      ∀ Q : Finset Face, Q ⊆ S → spaced (2^j) Q → Q.card ≤ P.card := by
  let D := S.powerset.filter (spaced (2^j))
  have h : D.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun _ hf => (notMem_empty _ hf).elim⟩⟩
  obtain ⟨P,hp,hm⟩ := exists_max_image D Finset.card h
  obtain ⟨hs,hf⟩ := mem_filter.mp hp
  exact ⟨P,mem_powerset.mp hs,hf,fun Q hq hh => hm Q (mem_filter.mpr ⟨mem_powerset.mpr hq,hh⟩)⟩

def net (S : Finset Face) (j : ℕ) := (max_exists S j).choose
def number (S : Finset Face) (j : ℕ) := (net S j).card

lemma net_subset (S : Finset Face) (j : ℕ) : net S j ⊆ S := (max_exists S j).choose_spec.1
lemma net_spaced (S : Finset Face) (j : ℕ) : spaced (2^j) (net S j) :=
  (max_exists S j).choose_spec.2.1
lemma le_number {j : ℕ} {S P : Finset Face} (hs : P ⊆ S) (hp : spaced (2^j) P) :
    P.card ≤ number S j := (max_exists S j).choose_spec.2.2 P hs hp

lemma number_le (S : Finset Face) (j : ℕ) : number S j ≤ S.card :=
  card_le_card (net_subset _ _)

lemma number_anti (S : Finset Face) {j i : ℕ} (h : i ≤ j) : number S j ≤ number S i :=
  le_number (net_subset S j) fun f hf g hg hn =>
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) h) (net_spaced S j f hf g hg hn)

lemma net_covers {S : Finset Face} {f : Face} (hf : f ∈ S) (j : ℕ) :
    ∃ g ∈ net S j, sep f g ≤ 2^j := by
  by_contra! h
  have hn : f ∉ net S j := fun hh => by simpa using h f hh
  have hh : spaced (2^j) (insert f (net S j)) := by
    intro x hx y hy hxy
    rcases mem_insert.mp hx with h₁|h₁ <;> rcases mem_insert.mp hy with h₂|h₂
    · exact (hxy (h₁.trans h₂.symm)).elim
    · rw [h₁]; exact h y h₂
    · rw [h₂,sep_comm]; exact h x h₁
    · exact net_spaced S j x h₁ y h₂ hxy
  have hc := le_number (insert_subset hf (net_subset S j)) hh
  rw [card_insert_of_notMem hn,number] at hc
  omega

lemma number_pos {S : Finset Face} (hn : S.Nonempty) (j : ℕ) : 1 ≤ number S j := by
  obtain ⟨f,hf⟩ := hn
  obtain ⟨g,hg,_⟩ := net_covers hf j
  exact card_pos.mpr ⟨g,hg⟩

private def tile (f : Face) (r : ℕ) : Finset Face :=
  (Icc f.1.1 (f.1.1+r) ×ˢ Icc f.1.2 (f.1.2+r)) ×ˢ {f.2}

private lemma tile_card (f : Face) (r : ℕ) : (tile f r).card = (r+1)^2 := by
  simp only [tile,card_product,card_singleton,mul_one,Int.card_Icc,pow_two]
  congr 1 <;> omega

private lemma tile_sep {x y f : Face} {r : ℕ} (hx : f ∈ tile x r) (hy : f ∈ tile y r) :
    x.2 = y.2 ∧ sep x y ≤ r := by
  simp only [tile,mem_product,mem_Icc,mem_singleton] at hx hy
  exact ⟨hx.2.symm.trans hy.2,by simp only [sep_le,boxDist,abs_eq_max_neg]; omega⟩

theorem tile_count {ι : Type} (B : Finset ι) (p : ι → Face) (P : Finset Face) (r R : ℕ)
    (hs : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → (p i).2 = (p j).2 → r < sep (p i) (p j))
    (hc : ∀ i ∈ B, ∃ g ∈ P, sep (p i) g ≤ R) :
    B.card * (r+1)^2 ≤ P.card * ((4*(R+r)+1)^2 * 2) := by
  let U (g : Face) := box g.1 (R+r) ×ˢ (univ : Finset Bool)
  have hd : (B : Set ι).PairwiseDisjoint (fun i => tile (p i) r) := by
    intro i hi j hj hn
    apply disjoint_left.mpr
    intro f h₁ h₂
    obtain ⟨he,hl⟩ := tile_sep h₁ h₂
    exact (hs i hi j hj hn he).not_ge hl
  have hsub : B.biUnion (fun i => tile (p i) r) ⊆ P.biUnion U := by
    intro f hf
    obtain ⟨i,hi,hh⟩ := mem_biUnion.mp hf
    obtain ⟨g,hg,he⟩ := hc i hi
    refine mem_biUnion.mpr ⟨g,hg,?_⟩
    have hx : sep f (p i) ≤ r := by
      change f ∈ tile (p i) r at hh
      simp only [tile,mem_product,mem_Icc,mem_singleton] at hh
      simp only [sep_le,boxDist,abs_eq_max_neg]; omega
    have hu := (sep_tri f (p i) g).trans (Nat.add_le_add hx he)
    simp only [sep_le,boxDist,abs_eq_max_neg] at hu
    simp [U,box]
    omega
  have h := (card_le_card hsub).trans card_biUnion_le
  rw [card_biUnion hd] at h
  simpa [tile_card,U,box_card] using h

theorem near_count {B : Finset Block} (hp : packing B) (F S : Finset Face) (k j : ℕ)
    (hs : sparse F k j B) (hl : ∀ b ∈ B, live F k j b) (hn : ∀ b ∈ B, near j b.S S) :
    B.card ≤ 1352 * number S j := by
  have hh (b : Block) (hb : b ∈ B) : ∃ f ∈ b.S, ∃ g ∈ net S j, sep f g ≤ 2*2^j := by
    obtain ⟨f,hf,x,hx,he⟩ := hn b hb
    obtain ⟨g,hg,hd⟩ := net_covers hx j
    exact ⟨f,hf,g,hg,(sep_tri f x g).trans (by omega)⟩
  choose! p h₁ h₂ using hh
  let r := (2^j:ℕ)/2
  have hd (b : Block) (hb : b ∈ B) (c : Block) (hc : c ∈ B) (hne : b ≠ c)
      (heq : (p b).2 = (p c).2) : r < sep (p b) (p c) := by
    by_contra! ht
    cases j with
    | zero =>
      have he : p b = p c := by
        simp only [r,pow_zero,sep,boxDist,abs_eq_max_neg] at ht
        exact Prod.ext (Prod.ext (by omega) (by omega)) heq
      exact disjoint_left.mp (hp hb hc hne) (h₁ b hb) (he.symm ▸ h₁ c hc)
    | succ j =>
      apply hs b hb c hc hne j (by omega) ((hl b hb).earlier (by omega)) ((hl c hc).earlier (by omega))
      exact ⟨p b,h₁ b hb,p c,h₁ c hc,by simpa [r,pow_succ] using ht⟩
  have h := tile_count B p (net S j) r (2*2^j) hd h₂
  have hb : 4*(2*2^j+r)+1 ≤ 26*(r+1) := by unfold r; omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (r+1)^2 by positivity)
  apply h.trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left hb 2))).trans_eq
  unfold number
  ring

end Orientation.Joint

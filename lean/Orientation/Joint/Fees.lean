import Orientation.Joint.Packing

/-! Count paid moves simultaneously for every possible final support.
When a block inside S gains one unit of fee, two nearby participants
were replaced by at most one. No history of the discarded blocks is needed. -/
noncomputable section
open Finset
open scoped Classical
namespace Orientation.Joint

def budget (S : Finset Face) (n : ℕ) := ∑ i ∈ range n, number S i
def debt (S : Finset Face) (b : Block) := if b.S ⊆ S then b.fee else 0
def closeBy (F S : Finset Face) (k j : ℕ) (b : Block) := live F k j b ∧ near j b.S S
def potential (F S : Finset Face) (k j : ℕ) (b : Block) :=
  debt S b + if closeBy F S k j b then 1 else 0

def paid (j : ℕ) (B : Finset Block) :=
  ∀ S, ∑ b ∈ B, debt S b ≤ 1352 * budget S j
def paying (F : Finset Face) (k j : ℕ) (B : Finset Block) :=
  ∀ S, ∑ b ∈ B, potential F S k j b ≤ 1352 * budget S (j+1)

variable {F S : Finset Face} {k j : ℕ} {b c d : Block} {B : Finset Block}

lemma paid.start (h : paid j B) (hp : packing B) (hs : sparse F k j B) :
    paying F k j B := by
  intro S
  let A := B.filter (closeBy F S k j)
  have hsub : A ⊆ B := filter_subset _ _
  have ha : packing A := fun _ hx _ hy => hp (hsub hx) (hsub hy)
  have hs' : sparse F k j A := fun _ hx _ hy => hs _ (hsub hx) _ (hsub hy)
  have hn := near_count ha F S k j hs' (fun _ h' => (mem_filter.mp h').2.1)
    (fun _ h' => (mem_filter.mp h').2.2)
  have he : ∑ b ∈ B, potential F S k j b = (∑ b ∈ B, debt S b) + A.card := by
    simp [potential,A,sum_add_distrib]
  rw [he,budget,sum_range_succ,mul_add]
  exact Nat.add_le_add (h S) hn

lemma paying.finish (h : paying F k j B) : paid (j+1) B := by
  intro S
  exact (sum_le_sum (fun _ _ => Nat.le_add_right _ _)).trans (h S)

lemma paid.member (h : paid j B) (hb : b ∈ B) :
    b.fee ≤ 1352 * budget b.S j := by
  have hh := single_le_sum (f := debt b.S) (fun _ _ => Nat.zero_le _) hb
  rw [show debt b.S b = b.fee by simp [debt]] at hh
  exact hh.trans (h _)

lemma Outcome.debt (hd : Outcome b c d) (S : Finset Face) :
    Joint.debt S d ≤ Joint.debt S b + Joint.debt S c + 1 := by
  cases hd <;> by_cases h₁ : b.S ⊆ S <;> by_cases h₂ : c.S ⊆ S <;>
    simp [Joint.debt,Block.keep,Block.join,union_subset_iff,h₁,h₂]

lemma potential_move (hb : sound F b) (hc : sound F c) (hl : live F k j b)
    (hr : live F k j c) (hn : near j b.S c.S) (hd : Outcome b c d) (S : Finset Face) :
    potential F S k j d ≤ potential F S k j b + potential F S k j c := by
  by_cases hs : d.S ⊆ S
  · have hh : near j b.S S ∧ near j c.S S := by
      have h₁ (h' : b.S ⊆ S) : near j b.S S ∧ near j c.S S :=
        ⟨(near_self hb.1 j).mono le_rfl Subset.rfl h',hn.symm.mono le_rfl Subset.rfl h'⟩
      have h₂ (h' : c.S ⊆ S) : near j b.S S ∧ near j c.S S :=
        ⟨hn.mono le_rfl Subset.rfl h',(near_self hc.1 j).mono le_rfl Subset.rfl h'⟩
      cases hd with
      | left => exact h₁ hs
      | right => exact h₂ hs
      | join ε => exact h₁ (subset_union_left.trans hs)
    have h₁ : closeBy F S k j b := ⟨hl,hh.1⟩
    have h₂ : closeBy F S k j c := ⟨hr,hh.2⟩
    have hh' := hd.debt S
    simp only [potential,h₁,h₂,↓reduceIte]
    split <;> omega
  · have he : debt S d = 0 := by simp [debt,hs]
    simp only [potential,he,zero_add]
    split
    next h =>
      rcases near_union.mp (h.2.mono le_rfl hd.subset Subset.rfl) with h'|h'
      · have hh : closeBy F S k j b := ⟨hl,h'⟩
        simp only [hh,↓reduceIte]
        omega
      · have hh : closeBy F S k j c := ⟨hr,h'⟩
        simp only [hh,↓reduceIte]
        omega
    · exact Nat.zero_le _

theorem paying.move (hp : paying F k j (insert b (insert c B)))
    (hb : sound F b) (hc : sound F c) (hl : live F k j b) (hr : live F k j c)
    (hn : near j b.S c.S) (hd : Outcome b c d) (hb' : b ∉ insert c B)
    (hc' : c ∉ B) (hd' : d ∉ B) : paying F k j (insert d B) := by
  intro S
  have hh := hp S
  rw [sum_insert hb',sum_insert hc'] at hh
  rw [sum_insert hd']
  exact (Nat.add_le_add_right (potential_move hb hc hl hr hn hd S) _).trans (by rwa [add_assoc])

lemma Outcome.live' (h : Outcome b c d) (hb : sound F b) (hc : sound F c)
    (hl : live F k j b) (hr : live F k j c) (hs : ∀ i, i < j → ¬near i b.S c.S) :
    live F k j d := by
  cases h with
  | left => exact hl
  | right => exact hr
  | join ε =>
    right
    apply le_trans _ (level_stop _ _)
    by_contra! ht
    exact hs _ ht (near_of_level hb.1 hc.1 subset_union_left subset_union_right le_rfl)

end Orientation.Joint

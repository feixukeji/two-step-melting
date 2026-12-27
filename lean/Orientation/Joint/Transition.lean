import Orientation.Joint.Initial

/-! Local moves of the finite separation procedure. -/
noncomputable section
open Real Finset
open scoped Classical
namespace Orientation.Joint

def sound (F : Finset Face) (b : Block) :=
  b.S.Nonempty ∧ b.S ⊆ F ∧ tight b ∧ ∀ f ∈ b.S, b.q f ≠ 0

def neutral (F : Finset Face) (b : Block) := ∑ f ∈ F, b.q f = 0

inductive Outcome (b c : Block) : Block → Prop where
  | left : Outcome b c b.keep
  | right : Outcome b c c.keep
  | join (ε : Bool) : Outcome b c (b.join c ε)

variable {b c d : Block} {B : Finset Block} {F : Finset Face}

lemma join_sound (hb : sound F b) (hc : sound F c) (hd : Disjoint b.S c.S) (ε : Bool) :
    sound F (b.join c ε) := by
  refine ⟨hb.1.mono subset_union_left,union_subset hb.2.1 hc.2.1,?_,?_⟩
  · intro f hf
    obtain ⟨h₁,h₂⟩ := not_or.mp (mt mem_union.mpr hf)
    cases ε <;> simp [Block.join,hb.2.2.1 f h₁,hc.2.2.1 f h₂]
  · intro f hf
    rcases mem_union.mp hf with h|h
    · have he := hc.2.2.1 f (disjoint_left.mp hd h)
      cases ε <;> simp [Block.join,he,hb.2.2.2 f h]
    · have he := hb.2.2.1 f (disjoint_right.mp hd h)
      cases ε <;> simp [Block.join,he,hc.2.2.2 f h]

lemma Outcome.sound' (h : Outcome b c d) (hb : sound F b) (hc : sound F c)
    (hd : Disjoint b.S c.S) : sound F d := by
  cases h with
  | left => exact hb
  | right => exact hc
  | join ε => exact join_sound hb hc hd ε

lemma Outcome.subset (h : Outcome b c d) : d.S ⊆ b.S ∪ c.S := by
  cases h with
  | left => exact subset_union_left
  | right => exact subset_union_right
  | join ε => exact Subset.rfl

lemma Outcome.apart' (h : Outcome b c d) (hb : apart b B) (hc : apart c B) :
    apart d B := fun i hi => Disjoint.mono_left h.subset
      (disjoint_union_left.mpr ⟨hb i hi,hc i hi⟩)

lemma apart.fresh (h : apart b B) (hb : b.S.Nonempty) : b ∉ B := by
  intro hh
  exact hb.ne_empty (disjoint_self.mp (h b hh))

variable {Λ : Region} {N : ℕ} {p : Fin N → Sample Λ} {s : Edge → ℝ}
  {h : Face → V} {β r : ℝ}

theorem expand_pair (hb : sound F b) (hc : sound F c) (hd : Disjoint b.S c.S)
    (h₁ : apart b B) (h₂ : apart c B)
    (ha : ∀ d, Outcome b c d → accepts p s h β r (gas (insert d B))) :
    accepts p s h β r (gas (insert b (insert c B))) := by
  have hh : apart b (insert c B) := by
    intro i hi
    rcases mem_insert.mp hi with h'|h'
    · rw [h']; exact hd
    · exact h₁ i h'
  have ht (d) (ho : Outcome b c d) : accepts p s h β r (act d (gas B)) := by
    have hs := ho.sound' hb hc hd
    have hu := ho.apart' h₁ h₂
    rw [← gas_insert hs.2.2.1 hu (hu.fresh hs.1)]
    exact ha d ho
  rw [gas_insert hb.2.2.1 hh (hh.fresh hb.1),gas_insert hc.2.2.1 h₂ (h₂.fresh hc.1),
    Block.convex]
  exact ((ht _ .left).scale (by norm_num)).add ((ht _ .right).scale (by norm_num)) |>.add
    (((ht _ (.join true)).add (ht _ (.join false))).scale (by norm_num))

lemma gas_neutral (hB : ∀ b ∈ B, neutral F b) (q : Charges) (hq : gas B q ≠ 0) :
    ∑ f ∈ F, q f = 0 := by
  rw [gas_eq] at hq
  obtain ⟨c,he,_⟩ := product_cases _ _ _ _ hq
  rw [he]
  simp only [Finset.sum_apply,Pi.smul_apply]
  rw [sum_comm]
  apply sum_eq_zero
  intro b _
  rw [← Finset.smul_sum,show ∑ f ∈ F, b.val.q f = 0 from hB b.val b.property,smul_zero]

lemma trim (hB : ∀ c ∈ B, neutral (faces Λ) c) (hb : sound (faces Λ) b)
    (hn : ¬neutral (faces Λ) b) (hd : apart b B) (ha : accepts p s h β r (gas B)) :
    accepts p s h β r (gas (insert b B)) := by
  rw [gas_insert hb.2.2.1 hd (hd.fresh hb.1)]
  apply ha.congr
  intro x
  have h₁ : gas B (charge x - b.q) = 0 := by
    by_contra h
    have hh := gas_neutral hB _ h
    simp only [Pi.sub_apply,sum_sub_distrib,charge_neutral,zero_sub,neg_eq_zero] at hh
    exact hn hh
  have h₂ : gas B (charge x + b.q) = 0 := by
    by_contra h
    have hh := gas_neutral hB _ h
    simp only [Pi.add_apply,sum_add_distrib,charge_neutral,zero_add] at hh
    exact hn hh
  simp [act,h₁,h₂]

end Orientation.Joint

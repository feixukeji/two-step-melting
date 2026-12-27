import Orientation.Joint.Disjoint

/-! The simultaneous Airy family for a terminal product. -/
noncomputable section
open Real Finset
namespace Orientation.Joint

def enumerate (k : ℕ) (b : Block) : Fin (count k b) ≃ ↥(selected b.S k) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

abbrev Index (k : ℕ) (B : Finset Block) := TestIndex (testsPer k B)
variable {k : ℕ} {F : Finset Face} {B : Finset Block}

def scaleOf (i : Index k B) := (enumerate k i.1.val i.2).val.1
def centerOf (i : Index k B) := (enumerate k i.1.val i.2).val.2

lemma event (i : Index k B) : chosen k i.1.val (scaleOf i) (centerOf i) := by
  have h := (enumerate k i.1.val i.2).property
  obtain ⟨ht,hp⟩ := mem_sigma.mp h
  have hh : scaleOf i < level i.1.val.S / 12 := mem_range.mp ht
  exact ⟨by omega,hp⟩

lemma event_inj {i j : Index k B} (hb : i.1.val = j.1.val)
    (ht : scaleOf i = scaleOf j) (hp : centerOf i = centerOf j) : i = j := by
  obtain ⟨b,n⟩ := i
  obtain ⟨c,m⟩ := j
  have hbc : b = c := Subtype.ext hb
  subst c
  have he : (enumerate k b.val n).val = (enumerate k b.val m).val := by
    generalize hx : (enumerate k b.val n).val = x
    generalize hy : (enumerate k b.val m).val = y
    have h₁ : x.1 = y.1 := by rw [← hx,← hy]; exact ht
    have h₂ : x.2 = y.2 := by rw [← hx,← hy]; exact hp
    cases x; cases y
    simp_all only
  have hnm := (enumerate k b.val).injective (Subtype.ext he)
  rw [hnm]

theorem simultaneous (hk : wide k) (F : Finset Face) (B : Finset Block)
    (_hp : packing B) (hs : separated k B)
    (hb : ∀ b ∈ B, sound F b ∧ isolated k b ∧ neutral F b) :
    Nonempty (AiryTests F (physical (labels B)) (testsPer k B) stressConstant) := by
  have hr := fun b h => (hb b h).1
  have halign (i : Index k B) :=
    align (selected_charge (hb _ i.1.property).2.1 (event i).1 (event i).2)
  choose l hl ha using halign
  choose w hw hg using fun i => make_test hk hs hr i.1.property (event i) (l i) (hl i)
  refine ⟨{
    χ := fun i => potentialOf (w i)
    D := fun i => ringEdges (centerOf i) (scaleOf i) (w i)
    disj := ?_
    supp := fun i e he => (hw i).support he
    bound := hg
    own := ?_
    other := ?_ }⟩
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨h₁,h₂,h₃⟩ := unique_test hk hs hr i.1.property j.1.property (event i) (event j)
      (hw i) (hw j) he hf
    exact hij (event_inj h₁ h₂ h₃)
  · intro i
    exact (ha i).trans_eq (own_work (hr _ i.1.property) (event i) (hw i)).symm
  · intro i j hj
    exact other_work hk hs i.1.property j.property (fun h => hj (Subtype.ext h.symm))
      (hr _ j.property) (hb _ j.property).2.2 (event i) (hw i)

end Orientation.Joint

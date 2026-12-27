import Orientation.Joint.Counting

/-! All analytic and combinatorial reductions meet at the construction of
a simultaneous family of discrete stresses. -/
noncomputable section
open Real Finset
namespace Orientation.Joint

abbrev labels (B : Finset Block) (b : ↥B) := b.val.q
abbrev testsPer (k : ℕ) (B : Finset Block) (b : ↥B) := count k b.val

theorem comparison_of_tests (k : ℕ) (C : ℝ) (hC : 0 < C)
    (htests : ∀ (F : Finset Face) (B : Finset Block), packing B → separated k B →
      (∀ b ∈ B, sound F b ∧ isolated k b ∧ neutral F b) →
      Nonempty (AiryTests F (physical (labels B)) (testsPer k B) C)) :
    ∃ a T : ℝ, 0 < a ∧ 0 < T ∧
    ∀ w₀ w, admissibleCore w₀ w → ∀ β : ℝ, 0 < β → T ≤ min 1 w₀ * β →
    ∀ Λ : Region, Λ.Nonempty → ∀ s h H, phaseBudget Λ h H →
      exp (-(1/β * extensionCost Λ s + 10800 * exp (-a * min 1 w₀ * β)/2 * H)) ≤
        gibbs Λ w β (fun z => cos (jointObs Λ s h z)) := by
  let A := max (↑(4*k+5000:ℕ):ℝ) localLoss
  have ha : ↑(4*k+5000:ℕ) ≤ A := le_max_left _ _
  have hl : localLoss ≤ A := le_max_right _ _
  have hA : 1 ≤ A := (by exact_mod_cast (show 1 ≤ 4*k+5000 by omega) :
    (1:ℝ) ≤ ↑(4*k+5000:ℕ)).trans ha
  obtain ⟨a,T,h₁,h₂,he⟩ := endpoint A C hA hC
  refine ⟨a,T,h₁,h₂,?_⟩
  intro w₀ w hw β hb hβ Λ _ s h H hH
  apply sample_comparison hw hb
  intro n N p
  change accepts p s h β _ (fun q => ∏ f ∈ faces Λ, onsite w β (alphabet n) (q f))
  apply separation hw hb n k
  intro B hp hs hu
  obtain ⟨tests⟩ := htests (faces Λ) B hp hs (fun b h' =>
    ⟨(hu b h').1,(hu b h').2.2.1,(hu b h').2.2.2.1⟩)
  have hb' (b : ↥B) := (hu b b.property).1
  choose o ho using fun b : ↥B => (hb' b).1
  have hinj : Function.Injective o := by
    intro b c hh
    by_contra hn
    have hd := hp b.property c.property (fun hv => hn (Subtype.ext hv))
    exact disjoint_left.mp hd (ho b) (hh.symm ▸ ho c)
  rw [gas_eq]
  apply he w₀ β hw.1 hb hβ Λ N p s h H hH ↥B (labels B) _ _ o
    (fun b => level b.val.S) (testsPer k B) (fun b => total k b.val.S)
    hinj (fun b => (hb' b).2.1 (ho b)) (fun b => (hb' b).inside' (ho b))
    (fun b => (hu b b.property).2.2.2.1) _ _ _ _ tests
  · intro i
    have hh : (1:ℝ) ≤ i.val.S.card := by exact_mod_cast card_pos.mpr (hb' i).1
    exact hh.trans (card_weight (hb' i))
  · intro i
    exact Nat.cast_le.mpr (level_total k (hb' i).1)
  · exact fun i => (terminal_bounds (hu i i.property) ha hl).1
  · exact fun i => (terminal_bounds (hu i i.property) ha hl).2

theorem conclusions_of_tests (k : ℕ) (C : ℝ) (hC : 0 < C)
    (htests : ∀ (F : Finset Face) (B : Finset Block), packing B → separated k B →
      (∀ b ∈ B, sound F b ∧ isolated k b ∧ neutral F b) →
      Nonempty (AiryTests F (physical (labels B)) (testsPer k B) C)) :
    Concentration ∧ LipConcentration ∧ WrappedConcentration ∧ FiniteVolume := by
  obtain ⟨a,T,ha,hT,he⟩ := comparison_of_tests k C hC htests
  exact bounds_of_comparison ha (by norm_num : (0:ℝ) < 10800) hT zero_lt_one he

end Orientation.Joint

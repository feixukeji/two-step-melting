import Orientation.Joint.Budget

/-! Test the expansion against a positive cone of finite kernels. Equality
on realizable charges suffices throughout the expansion. -/
noncomputable section
open Real
namespace Orientation.Joint

def accepts {Λ : Region} {N : ℕ} (p : Fin N → Sample Λ) (s : Edge → ℝ) (h : Face → V)
    (β r : ℝ) (w : Charges → ℝ) : Prop :=
  Compare (fun i j => elasticFactor β (p i-p j) * w (charge (p i-p j)))
    (fun i => obs s h (p i)) r

section
variable {Λ : Region} {N : ℕ} {p : Fin N → Sample Λ} {s : Edge → ℝ} {h : Face → V}
  {β r : ℝ} {w v : Charges → ℝ}

lemma accepts.add (hw : accepts p s h β r w) (hv : accepts p s h β r v) :
    accepts p s h β r (w+v) := by
  unfold accepts at *
  simp only [Pi.add_apply,mul_add]
  exact hw.add hv

lemma accepts.scale (hw : accepts p s h β r w) {a : ℝ} (ha : 0 ≤ a) :
    accepts p s h β r (a • w) := by
  unfold accepts at *
  convert hw.scale ha using 1
  funext i j
  simp [mul_left_comm]

lemma accepts.congr (hw : accepts p s h β r w)
    (he : ∀ x : Sample Λ, w (charge x) = v (charge x)) :
    accepts p s h β r v := by
  unfold accepts at *
  simp_rw [he] at hw
  exact hw
end

theorem endpoint (A C : ℝ) (hA : 1 ≤ A) (hC : 0 < C) :
    ∃ a T : ℝ, 0 < a ∧ 0 < T ∧
    ∀ w₀ β : ℝ, 0 < w₀ → 0 < β → T ≤ min 1 w₀ * β →
    ∀ (Λ : Region) (N : ℕ) (p : Fin N → Sample Λ) (s : Edge → ℝ) (h : Face → V) (H : ℝ),
    phaseBudget Λ h H →
    ∀ (α : Type) [Fintype α] (ρ : α → Charges) (x : α → Charges →+ Charges) (K : α → ℝ)
      (o : α → Face) (J m : α → ℕ) (L : α → ℝ),
    Function.Injective o → (∀ i, o i ∈ faces Λ) →
    (∀ i, inside (faces Λ) (ρ i) (o i) (2^J i)) →
    (∀ i, ∑ f ∈ faces Λ, ρ i f = 0) →
    (∀ i, 1 ≤ weightSq (faces Λ) (ρ i)) →
    (∀ i, (J i:ℝ) ≤ L i) →
    (∀ i, L i ≤ A * (weightSq (faces Λ) (ρ i) + m i)) →
    (∀ i, |K i| ≤ exp (A * L i - (β*w₀-A) * weightSq (faces Λ) (ρ i))) →
    AiryTests (faces Λ) (physical ρ) m C →
    accepts p s h β (1/β * extensionCost Λ s + 10800 * exp (-a * min 1 w₀ * β)/2 * H)
      (productWeight ρ x K) := by
  obtain ⟨c,T,hc,hT,hact⟩ := activity A C hA hC
  refine ⟨c/2,max T (8/c),by positivity,lt_max_of_lt_left hT,?_⟩
  intro w₀ β hw hb ht Λ N p s h H hB α _ ρ x K o J m L ho hf hs hn hW hj hl hK tests
  let t := c * (min 1 w₀ * β)
  have hp : 8 ≤ t := by
    rw [show t = min 1 w₀ * β * c from mul_comm _ _]
    exact (div_le_iff₀ hc).mp ((le_max_right _ _).trans ht)
  have hz (i : α) : |damp K m β C i| ≤ exp (-t * (weightSq (faces Λ) (ρ i) + J i)) ∧
      |damp K m β C i| ≤ 1/4 := by
    obtain ⟨h₁,h₂⟩ := hact w₀ β _ _ _ _ _ hw hb (hW i)
      (Nat.cast_nonneg (m i)) le_rfl ((Nat.cast_nonneg _).trans (hj i))
      (hl i) ((le_max_left _ _).trans ht) (hK i)
    refine ⟨h₁.trans (exp_le_exp.mpr ?_),h₁.trans h₂⟩
    rw [neg_mul]
    exact mul_le_mul_of_nonpos_left (add_le_add_right (hj i) _) (by linarith : -t ≤ 0)
  have hρ (i : α) : ρ i ≠ 0 := by
    intro hi
    have hl := hW i
    norm_num [weightSq,hi] at hl
  obtain ⟨δ,hδ,hd⟩ := phase_cost hB ho hf hs hn hW hp (fun i => (hz i).1)
  apply (branch_compare p hb hC tests hρ x s h δ (fun i => (hz i).2) hδ).weaken
  rw [show -(c/2) * min 1 w₀ * β = -t/2 by unfold t; ring]
  rw [div_mul_eq_mul_div,one_mul]
  linarith only [hd]

theorem conclusions_of_expansion {a T : ℝ} (ha : 0 < a) (ht : 0 < T)
    (he : ∀ w₀ w, admissibleCore w₀ w → ∀ β : ℝ, 0 < β → T ≤ min 1 w₀ * β →
      ∀ Λ : Region, Λ.Nonempty → ∀ (s : Edge → ℝ) h H, phaseBudget Λ h H →
      ∀ n N : ℕ, ∀ p : Fin N → Sample Λ,
      accepts p s h β (1/β * extensionCost Λ s + 10800 * exp (-a * min 1 w₀ * β)/2 * H)
        (fun q => ∏ f ∈ faces Λ, onsite w β (alphabet n) (q f))) :
    Concentration ∧ LipConcentration ∧ WrappedConcentration ∧ FiniteVolume := by
  apply bounds_of_comparison ha (show (0:ℝ) < 10800 by norm_num) ht zero_lt_one
  intro w₀ w hw β hb hβ Λ hn s h H hH
  apply sample_comparison hw hb
  exact he w₀ w hw β hb hβ Λ hn s h H hH

end Orientation.Joint

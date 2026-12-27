import Melting.Upper.CoarsePosition

/-! Only the block comparison and the angular estimate in the coarse
model are needed after the proof of the position estimate. -/
noncomputable section
open Orientation Real
namespace Melting
open Upper

def AngularBlock : Prop :=
  ∀ K₀ t C : ℝ, 0 < K₀ → ∀ L : ℕ, 0 < L → Parameters (1+K₀) t C (L^2) →
    ∀ K, 0 < K → K ≤ K₀ → ∀ α, α ≠ 0 → ShiftBound L (Gaussian.gamma t) K α

def PositionUpper : Prop :=
  ∀ K₀ : ℝ, 0 < K₀ → ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ K, 0 < K → K ≤ K₀ →
    ∀ β, 0 < β → β ≤ b₀ → ∀ δ, Valid δ →
      ∀ v, Wave v → ExpUpper (Bulk δ) (Gv₀ (K/β) β v)

theorem Upper.threshold (pin : BlockComparison) (K₀ : ℝ) :
    ∃ (t C : ℝ) (L : ℕ), 0 < L ∧ Parameters (1+K₀) t C (L^2) ∧
      ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ K β : ℝ, 0 < K → 0 < β → β ≤ b₀ → ∀ δ, Valid δ →
        ∀ Λ x y, Bulk δ Λ x y → ∀ m, m = side L δ (radius x y) → 2 ≤ m →
        (∀ v, Wave v → Gv₀ (K/β) β v Λ x y ≤ cPos L m (Gaussian.gamma t) K v) ∧
        ∀ α, Gα₀ (K/β) β α Λ x y ≤ cAng L m (Gaussian.gamma t) K α := by
  obtain ⟨t,C,L,hL,H⟩ := parameters (1+K₀)
  obtain ⟨M,hM,hpin⟩ := pin L hL
  have hg := Gaussian.gamma_pos H.ht
  refine ⟨t,C,L,hL,H,min (Gaussian.gamma t) 2/(1+M),by positivity,?_⟩
  intro K β hk hb hb'
  exact hpin (Gaussian.gamma t) K β hg hk hb
    (by linarith only [hb,(le_div_iff₀ (by positivity)).mp hb'])

theorem position_of_blocks (pin : BlockComparison) : PositionUpper := by
  intro K₀ _
  obtain ⟨t,C,L,hL,H,b₀,hb,h⟩ := threshold pin K₀
  refine ⟨b₀,hb,?_⟩
  intro K hk hK β hp hu δ hd
  exact position_of_comparison H hL hk hK hp hd
    (fun Λ x y hxy m he hm => (h K β hk hp hu δ hd Λ x y hxy m he hm).1)

theorem u_of_comparison_and_shift (pin : BlockComparison) (shift : AngularBlock) : U := by
  intro K₀ h₀
  obtain ⟨t,C,L,hL,H,b₀,hb,h⟩ := threshold pin K₀
  refine ⟨b₀,hb,?_⟩
  intro K hk hK β hp hu δ hd
  have hpin := h K β hk hp hu δ hd
  refine ⟨position_of_comparison H hL hk hK hp hd
    (fun Λ x y hxy m he hm => (hpin Λ x y hxy m he hm).1),?_⟩
  intro α ha
  obtain ⟨M,a,hM,ht,m₀,hb'⟩ := (shift _ _ _ h₀ _ hL H K hk hK α ha).decay hL ha
  refine transfer_pow (m₀ := max 2 m₀) hL hd.1
    (fun Λ x y => gibbs_bounded (div_pos hk hp) hp Λ
      (fun s => cos (α * (omega x s - omega y s))) (fun _ => abs_cos_le_one _))
    hM ht (le_trans (by decide : 1 ≤ (2:ℕ)) (le_max_left _ _)) ?_
  intro Λ x y hxy m he hm
  exact ((hpin Λ x y hxy m he (max_le_iff.mp hm).1).2 α).trans
    (hb' _ (max_le_iff.mp hm).2)

end Melting

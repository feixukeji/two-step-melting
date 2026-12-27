import Melting.Upper.BlockBound

/-! The comparison on the cofinal dyadic sequence of side lengths.
This pins both the exterior and the fine potential in a single application
of positivity of the restricted signed density. -/
noncomputable section
open Orientation MeasureTheory Real
namespace Melting.Upper.Block

lemma leaf_card (d : ℕ) : Fintype.card (Leaves d) = ((2:ℕ)^d)^2 := by
  unfold Leaves
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_mul,mul_comm, pow_mul]
  norm_num

lemma gibbs_eq_mean {Λ : Region} {K β : ℝ} (hk : 0 < K) (hb : 0 < β)
    (F : Plane Λ →ₗ[ℝ] ℝ) (f : State → ℝ)
    (h : ∀ z, cos ((encoding₀ Λ).row F z) = f (fill Λ 0 z)) :
    gibbs Λ (quadratic (K/β)) β f =
      Melting.mean (reference Λ) (H₀ K β) ((encoding₀ Λ).row F) := by
  unfold Melting.mean gibbs resample Orientation.mass
  simp_rw [original_weight hk hb,h]

variable {Λ : Region} {K β γ δ : ℝ} {x y : T} {m n d : ℕ}

theorem compare (e : Leaves d ≃ Fin (n+1))
    (hk : 0 < K) (hβ : 0 < β) (hγ : 0 < γ) (hsmall : β * price d ≤ min γ 2)
    (hd : Valid δ) (hb : Bulk δ Λ x y) (hm : 10 ≤ m) (hs : m = side (2^d) δ (radius x y))
    (F : Plane Λ →ₗ[ℝ] ℝ) (f g : State → ℝ)
    (hf : ∀ z, cos ((encoding₀ Λ).row F z) = f (fill Λ 0 z))
    (h : ∀ (p : Points (hex m) n) (z : Sample Λ),
      sampleB z = move x (sectionField _ e (coordinates _ _ p)) →
      f (fill Λ 0 z) = g (fill (hex m) 0 p.1)) :
    gibbs Λ (quadratic (K/β)) β f ≤ coarse (2^d) m γ K g := by
  have hn : ((2:ℕ)^d)^2 = n+1 := by
    rw [← leaf_card,Fintype.card_congr e,Fintype.card_fin]
  rw [gibbs_eq_mean hk hβ F f hf,coarse,Gaussian.coarse_eq,hn]
  have hr (p) := realize e hd hb hm hs p
  apply block_test hk hβ hγ (embedding Λ x m e) (energy_bound e hd hb hm hs hk hβ hγ hsmall)
    _ F (fun p => g (fill (hex m) 0 p))
  · intro p
    obtain ⟨z,hz⟩ := hr p
    rw [← h p z hz,← hf z,row_eq,realization_bonds e hz]
  · intro p
    obtain ⟨z,hz⟩ := hr p
    exact ⟨z,realization_bonds e hz⟩

theorem dyadic (hk : 0 < K) (hβ : 0 < β) (hγ : 0 < γ) (hsmall : β * price d ≤ min γ 2)
    (hd : Valid δ) (hb : Bulk δ Λ x y) (hm : 10 ≤ m) (hs : m = side (2^d) δ (radius x y)) :
    (∀ v, Wave v → Gv₀ (K/β) β v Λ x y ≤ cPos (2^d) m γ K v) ∧
      ∀ α, Gα₀ (K/β) β α Λ x y ≤ cAng (2^d) m γ K α := by
  let n := ((2:ℕ)^d)^2-1
  have hn : n+1 = ((2:ℕ)^d)^2 := Nat.sub_add_cancel (by exact one_le_pow₀ (one_le_pow₀ (by norm_num)))
  let e := Fintype.equivOfCardEq (show Fintype.card (Leaves d) = Fintype.card (Fin (n+1)) by
    rw [leaf_card,Fintype.card_fin,hn])
  constructor
  · intro v hv
    obtain ⟨F,he⟩ := position_eq (Λ := Λ) x y hv.1
    exact compare e hk hβ hγ hsmall hd hb hm hs F (position v x y)
      (fun s => cos (dot v (u s 0))) (position_zero he)
      (fun _ _ h => (observed e hd hb hm hs h).1 v hv)
  · intro α
    apply compare e hk hβ hγ hsmall hd hb hm hs (angular Λ α x y)
      (fun s => cos (α*(omega x s - omega y s))) (fun s => cos (α*omega 0 s / (↑(2^d:ℕ):ℝ)))
      (angular_zero α x y)
    intro p z h
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (observed e hd hb hm hs h).2 α

end Melting.Upper.Block

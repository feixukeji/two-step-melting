import Melting.Upper.Embedding

/-! Both observables and the action on an embedded dyadic section. -/
noncomputable section
open Orientation Real Finset
namespace Melting.Upper.Block

def squareAt (x : T) (r : ℤ) : Region :=
  Icc (x.1-r) (x.1+r) ×ˢ Icc (x.2-r) (x.2+r)

lemma square_box (x : T) (r : ℤ) (hr : 0 ≤ r) : IsBox (squareAt x r) := by
  refine ⟨⟨x,by simp [squareAt,hr]⟩,x.1-r,x.1+r,x.2-r,x.2+r,?_⟩
  intro i j; simp [squareAt,and_assoc]

lemma square_mem (x z : T) (r : ℤ) : z ∈ squareAt x r ↔ near r (z-x) := by
  simp [squareAt,near,abs_le]
  omega

variable {Λ : Region} {m n d : ℕ} {x y : T} {δ : ℝ}
    (e : Leaves d ≃ Fin (n+1)) (hd : Valid δ) (hb : Bulk δ Λ x y)
    (hm : 10 ≤ m) (hs : m = side (2^d) δ (radius x y))

include hd hb hm hs

omit hb in
lemma position_outside {p : Points (hex m) n} {z : Sample Λ}
    (hz : sampleB z = move x (sectionField _ e (coordinates _ _ p))) :
    reduce (u (fill Λ 0 z) y) = 0 := by
  let r := (2:ℤ)^d * (m+3:ℤ)-2
  have hr : 0 ≤ r := by
    have hh := one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2) (n := d)
    unfold r
    nlinarith [Int.natCast_nonneg m]
  let S := squareAt x r
  have hy : y ∉ S := by
    intro h
    have ht := near_radius ((square_mem _ _ _).mp h)
    unfold r at ht
    push_cast at ht
    have hle := mul_le_of_le_one_left (show 0 ≤ radius x y from Real.sqrt_nonneg _) hd.2
    linarith only [room hd hm hs,hle,ht]
  let f := fun i => reduce (u (fill Λ 0 z) i)
  have he (i) (hi : i ∉ edges S) : f (head i) = f (tail i) := by
    apply sub_eq_zero.mp
    have h : sampleB z i = 0 := by
      rw [hz]
      by_contra hn
      have hh := (near_tail (anchor e (coordinates _ _ p) (back x i) hn)).1
      rw [back_tail] at hh
      apply hi
      rw [edge_mem_iff]
      left
      exact (square_mem _ _ _).mpr (by unfold r; rwa [show (2:ℤ)^d*(m+3:ℤ)-2 =
        2^d*(m+3:ℤ)-3+1 by ring])
    change reduce (u (fill Λ 0 z) _) - reduce (u (fill Λ 0 z) _) = _
    rw [← sample_potential (fill Λ 0 z) i]
    exact (congrArg reduce h).trans (map_zero _)
  obtain ⟨v,hv⟩ := exterior_constant (square_box _ _ hr) f he
  obtain ⟨i,_,hi⟩ := (Set.infinite_univ (α := T)).exists_notMem_finset (S ∪ Λ)
  rw [mem_union,not_or] at hi
  change f y = 0
  rw [hv y hy,← hv i hi.1]
  unfold f
  rw [exterior_u z hi.2,map_zero]

lemma observed {p : Points (hex m) n} {z : Sample Λ}
    (hz : sampleB z = move x (sectionField _ e (coordinates _ _ p))) :
    (∀ v, Wave v → position v x y (fill Λ 0 z) =
      cos (dot v (u (fill (hex m) 0 p.1) 0))) ∧
    ∀ α : ℝ, cos (α*(omega x (fill Λ 0 z) - omega y (fill Λ 0 z))) =
      cos (α*omega 0 (fill (hex m) 0 p.1) / (2:ℝ)^d) := by
  constructor
  · intro v hv
    apply wave_reduce hv.1
    rw [map_sub,position_outside e hd hm hs hz,sub_zero]
    exact position_origin e hz
  · intro α
    have hy : omega y (fill Λ 0 z) = 0 := by
      unfold omega
      rw [sum_eq_zero,zero_div]
      intro i hi
      have hh : sampleB z i = 0 := by
        rw [hz]
        exact by_contra fun h => (section_inside e _ hd hb hm hs i h).2 hi
      change dot _ (sampleB z i) = _
      simp [hh,dot]
    rw [hy,sub_zero,realization_spin e hz]
    ring_nf

lemma energy_bound {β K γ : ℝ} (hk : 0 < K) (hβ : 0 < β) (hγ : 0 < γ)
    (hsmall : β * price d ≤ min γ 2) (X : Data (hex m) n) :
    original Λ K β (embedding Λ x m e X) ≤ raised (hex m) n K γ X := by
  obtain ⟨he,hc⟩ := section_cost e X
  have hel : elasticSq Λ (embedding Λ x m e X) ≤
      price d * (elasticSq (hex m) X.1 + chargeCost (hex m) n X) := by
    rw [elastic_eval,encoded e hd hb hm hs]
    apply le_trans _ (he ((edges Λ).image (back x)))
    rw [sum_image (back_inj x).injOn]
    exact le_of_eq (sum_congr rfl fun j _ => by simp [P,move,back_dir])
  have hcurl : curlSq Λ (embedding Λ x m e X) ≤ chargeCost (hex m) n X := by
    have hf : Function.Injective (backF x) := by
      rintro ⟨i,k⟩ ⟨j,l⟩ h
      simpa [backF] using h
    rw [curl_eval,encoded e hd hb hm hs]
    apply le_trans _ (hc ((faces Λ).image (backF x)))
    rw [sum_image hf.injOn]
    exact le_of_eq (sum_congr rfl fun j _ => by rw [move_curl])
  have h₁ : 0 ≤ elasticSq (hex m) X.1 := by rw [elastic_eval]; exact sum_nonneg fun _ _ => sq_nonneg _
  have h₂ : 0 ≤ curlSq (hex m) X.1 := by rw [curl_eval]; exact sum_nonneg fun _ _ => sq_nonneg' _
  have h₃ : 0 ≤ chargeCost (hex m) n X := by
    rw [charge_eval]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg' _
  rw [original_eval,raised_eval,← combined]
  obtain ⟨ha,hb'⟩ := le_min_iff.mp hsmall
  linarith only [mul_le_mul_of_nonneg_left hel hβ.le,mul_le_mul_of_nonneg_left hcurl hk.le,
    mul_le_mul_of_nonneg_right ha h₁,mul_le_mul_of_nonneg_right hb' h₃,mul_nonneg hγ.le h₂]

end Melting.Upper.Block

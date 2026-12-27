import Orientation.Joint.Paths

/-! The phase of a neutral cluster relative to one of its sites. -/
noncomputable section
open Real
namespace Orientation.Joint

def weightSq (F : Finset Face) (ρ : Charges) := ∑ f ∈ F, sq (lat (ρ f))
def inside (F : Finset Face) (ρ : Charges) (o : Face) (D : ℕ) :=
  ∀ f ∈ F, ρ f ≠ 0 → boxDist o.1 f.1 ≤ D

lemma center_bound (f o : Face) {D : ℕ} (hd : 1 ≤ D) (hf : boxDist o.1 f.1 ≤ D) :
    √(sq (center f - center o)) ≤ 6 * D := by
  let v (f : Face) := (if f.2 then (1:ℝ)/3 else 2/3) • lat (a+b)
  have hv (g : Face) : √(sq (v g)) ≤ 2 := by
    rw [sqrt_le_iff]
    constructor
    · norm_num
    unfold v
    split <;> norm_num [sq,dot,lat,cart,a,b] <;>
      nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have h₀ := radius_box o.1 f.1
  rw [radius_symm] at h₀
  have h₁ : (boxDist o.1 f.1:ℝ) ≤ D := by exact_mod_cast hf
  have h₂ : (1:ℝ) ≤ D := by exact_mod_cast hd
  rw [show center f - center o = (lat f.1 - lat o.1) + (v f + -v o) by
    change lat f.1 + v f - (lat o.1 + v o) = _; abel]
  apply (length_add _ _).trans
  have h₃ := length_add (v f) (-v o)
  rw [show ∀ x : V, sq (-x) = sq x from fun x => by simp [sq,dot]] at h₃
  unfold radius at h₀
  linarith [hv f,hv o]

lemma dot_length (v : V) (m : T) :
    |dot v (lat m)| ≤ √(sq v) * sq (lat m) := by
  by_cases hz : m = 0
  · simp [hz,dot]
  have hl : √(sq (lat m)) ≤ sq (lat m) :=
    (sqrt_le_iff.mpr ⟨sq_nonneg' _,by nlinarith [lattice_gap hz]⟩)
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (sqrt_nonneg _))
  rw [← sqrt_mul (sq_nonneg' _),← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (sq_dot_le _ _)

theorem cluster_phase {F : Finset Face} {ρ : Charges} (hn : ∑ f ∈ F, ρ f = 0)
    (h : Face → V) (o : Face) (D : ℕ) (M : ℝ) (hm : 0 ≤ M)
    (hc : ∀ f ∈ F, ρ f ≠ 0 → Close (h f) (h o) (6 * D * √M)) :
    ∃ δ : ℝ, (∃ n : ℤ, probe F h ρ = δ + n * (2*π)) ∧
      δ^2 ≤ 36 * (D:ℝ)^2 * weightSq F ρ ^ 2 * M := by
  have H (f : Face) : ∃ n : ℤ,
      |-dot (h f) (lat (ρ f)) + dot (h o) (lat (ρ f)) - n * (2*π)| ≤
        (6 * D * √M) * sq (lat (ρ f)) ∨ f ∉ F := by
    by_cases hf : f ∈ F
    · by_cases hz : ρ f = 0
      · exact ⟨0,Or.inl (by simp [hz,dot])⟩
      obtain ⟨R,hr,hh⟩ := hc f hf hz
      obtain ⟨n,he⟩ := reciprocal_integer hr
      refine ⟨-n (ρ f),Or.inl ?_⟩
      rw [Int.cast_neg,neg_mul,← he]
      rw [show -dot (h f) (lat (ρ f)) + dot (h o) (lat (ρ f)) - -dot R (lat (ρ f)) =
          -dot (h f - h o - R) (lat (ρ f)) by simp [dot]; ring,abs_neg]
      exact (dot_length _ _).trans (mul_le_mul_of_nonneg_right hh (sq_nonneg' _))
    · exact ⟨0,Or.inr hf⟩
  choose n hn' using H
  let r (f : Face) := -dot (h f) (lat (ρ f)) + dot (h o) (lat (ρ f)) - n f * (2*π)
  refine ⟨∑ f ∈ F, r f,⟨∑ f ∈ F, n f,?_⟩,?_⟩
  · have hz : ∑ f ∈ F, lat (ρ f) = 0 := by
      change ∑ f ∈ F, latticeMap (ρ f) = _
      rw [← map_sum,hn,map_zero]
    have he : ∑ f ∈ F, dot (h o) (lat (ρ f)) = 0 := by
      simpa only [dot,Prod.fst_sum,Prod.snd_sum,Finset.mul_sum,Finset.sum_add_distrib] using
        (show dot (h o) (∑ f ∈ F, lat (ρ f)) = 0 by rw [hz]; simp [dot])
    simp only [probe,AddMonoidHom.coe_mk,ZeroHom.coe_mk,r,Finset.sum_sub_distrib,
      Finset.sum_add_distrib,he,add_zero,Int.cast_sum,← Finset.sum_mul,sub_add_cancel]
  · have hb : |∑ f ∈ F, r f| ≤ 6 * D * √M * weightSq F ρ := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      rw [weightSq,Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => (hn' i).resolve_right (not_not.mpr hi)
    have hh := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs,mul_pow,mul_pow,sq_sqrt hm] at hh
    linarith only [hh]

lemma lip_close {F : Finset Face} {ρ : Charges} {h : Face → V} {o : Face} {D : ℕ}
    (ho : o ∈ F) (hd : 1 ≤ D) (hs : inside F ρ o D) {L : ℝ} (hl : 0 ≤ L)
    (hc : ∀ f ∈ F, ∀ g ∈ F, sq (h f - h g) ≤ L * sq (center f - center g))
    (f : Face) (hf : f ∈ F) (hn : ρ f ≠ 0) : Close (h f) (h o) (6 * D * √L) := by
  refine ⟨0,reciprocal_zero,?_⟩
  rw [sub_zero]
  apply (sqrt_le_sqrt (hc f hf o ho)).trans
  rw [sqrt_mul hl,mul_comm]
  exact mul_le_mul_of_nonneg_right (center_bound _ _ hd (hs f hf hn)) (sqrt_nonneg _)

end Orientation.Joint

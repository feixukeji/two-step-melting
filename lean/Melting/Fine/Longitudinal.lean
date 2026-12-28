import Melting.Fine.Trial

/-! The finite-box variational lower estimate for the longitudinal
power, with the boundary error separated from the bulk error. -/
noncomputable section
open Orientation Real Finset Filter
open scoped Topology
namespace Melting.Fine.Strain
variable {w β r : ℝ} {k : V}

lemma face_count (Λ : Region) : 2*Λ.card ≤ (faces Λ).card := by
  let j := fun f : Face => if f.2 then f else (f.1-a,false)
  have hi : Function.Injective j := by
    rintro ⟨x,i⟩ ⟨y,l⟩
    cases i <;> cases l <;> simp [j]
  have hs : (Λ ×ˢ (univ : Finset Bool)).image j ⊆ faces Λ := by
    intro f hf
    obtain ⟨⟨x,i⟩,hx,rfl⟩ := mem_image.mp hf
    have h := (mem_product.mp hx).1
    cases i <;> simp [j,face_up,face_down,h]
  simpa [card_image_of_injective _ hi,mul_comm] using card_le_card hs

lemma count_edges (Λ : Region) : (edges Λ).card ≤ 6*Λ.card := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun (x : T) (_ : x ∈ Λ) => (card_stars x).1)).trans
  simp [mul_comm]

lemma norm_sum (Λ : Region) (hk : k ≠ 0) :
    hSum (planeTest cos k (direction k)) Λ + hSum (planeTest sin k (direction k)) Λ =
      (faces Λ).card := by
  rw [hSum,hSum,← sum_add_distrib]
  have he (x : ℝ) : Orientation.sq (x • direction k) = x^2 := by
    rw [← mul_one (x^2),← direction_unit hk]; simp [Orientation.sq,dot]; ring
  simp [planeTest,phaseAt,he,cos_sq_add_sin_sq]

lemma power_sum (hw : 0 < w) (hb : 0 < β) (Λ : Region) (k e : V) :
    power w β k (realPol e) Λ = moment Λ w β (planeTest cos k e) +
      moment Λ w β (planeTest sin k e) := by
  have hr : polField k (realPol e) Complex.re = planeTest cos k e := by
    funext f; ext <;>
      simp [polField,realPol,coord,planeTest,phaseAt,Orientation.wave,Upper.phase_re,mul_comm]
  have hi : polField k (realPol e) Complex.im = planeTest sin k e := by
    funext f; ext <;>
      simp [polField,realPol,coord,planeTest,phaseAt,Orientation.wave,Upper.phase_im,mul_comm]
  rw [power,avg,gibbs_amp _ _ _ (admissible_quadratic hw) hb,hr,hi]
  rfl

def bulkFee (w β r : ℝ) (k : V) := 192*β*w*Orientation.sq k + 36864*curvature r
def wallFee (w β r : ℝ) (k : V) :=
  16*β*w*wall k + 576*curvature r * heightBound k ^ 2

lemma fee_bound (hw : 0 < w) (hb : 0 < β) (hk : k ≠ 0) {p q : ℝ → ℝ}
    (hp : Profile p q) (hh : Smooth (trial p k) (heightBound k)) (hq : ∀ x, |q x| ≤ 1)
    (x : T) (n : ℕ) :
    penalty (box x n) w β r (heightBound k) (trial p k) (planeTest q k (direction k)) ≤
      bulkFee w β r k * (n+1:ℝ)^2 + wallFee w β r k * (n+1:ℝ) := by
  have he : ((edges (box x n)).card:ℝ) ≤ 6*(n+1:ℝ)^2 := by
    have hh := count_edges (box x n)
    rw [card_box] at hh
    exact_mod_cast hh
  have hr : ((rim (box x n)).card:ℝ) ≤ 12*(n+1:ℝ) := by exact_mod_cast rim_bound x n
  have hu := curvature_nonneg r
  unfold penalty budget bulkFee wallFee
  linarith only [mul_le_mul_of_nonneg_left (trial_error hk hp hh hq x n)
    (show 0 ≤ β*w by positivity),mul_le_mul_of_nonneg_left he hu,
    mul_le_mul_of_nonneg_left hr (mul_nonneg hu (sq_nonneg (heightBound k)))]

theorem finite_longitudinal (hw : 0 < w) (hb : 0 < β) (hr : Small r) (he : π*r = rate w β)
    (hk : k ≠ 0) (x : T) (n : ℕ) :
    (β*w-2*bulkFee w β r k)*(n+1:ℝ)^2 - 2*wallFee w β r k*(n+1:ℝ) ≤
      (β*w)^2 * power w β k (realPol (direction k)) (box x n) := by
  let p := fun x => -cos x
  have hp : Profile sin cos := ⟨hasDerivAt_sin,abs_cos_sub_cos_le⟩
  have hq : Profile p sin := by
    refine ⟨fun x => ?_,abs_sin_sub_sin_le⟩
    have h := (hasDerivAt_cos x).neg
    rw [neg_neg] at h
    exact h
  have hs := trial_control hk abs_sin_le_one abs_sin_sub_sin_le
  have ht : Smooth (trial p k) (heightBound k) := trial_control hk
    (fun x => by simpa [p] using abs_cos_le_one x)
    (fun x y => by rw [show p x-p y = -(cos x-cos y) by unfold p; ring,abs_neg]
                   exact abs_cos_sub_cos_le x y)
  have h₁ := charge_lower hw hb hr he hs (planeTest cos k (direction k)) (box x n)
  have h₂ := charge_lower hw hb hr he ht (planeTest sin k (direction k)) (box x n)
  have h₃ : 2*(n+1:ℝ)^2 ≤ hSum (planeTest cos k (direction k)) (box x n) +
      hSum (planeTest sin k (direction k)) (box x n) := by
    rw [norm_sum _ hk]
    have h := face_count (box x n)
    rw [card_box] at h
    exact_mod_cast h
  rw [power_sum hw hb]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (mul_pos hb hw).le,
    fee_bound (r := r) hw hb hk hp hs abs_cos_le_one x n,
    fee_bound (r := r) hw hb hk hq ht abs_sin_le_one x n]

theorem coefficient_lower (hw : 0 < w) (hb : 0 < β) (hr : Small r) (he : π*r = rate w β)
    (hk : k ≠ 0) :
    1 - 73728 * curvature r / (β*w) - 384*Orientation.sq k ≤ coefficient w β k := by
  let c := β*w-2*bulkFee w β r k
  have ht := (intensity_limit hw hb k (realPol (direction k)) 0).const_mul ((β*w)^2)
  have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    (2*wallFee w β r k)
  have hl := (tendsto_const_nhds (x := c)).sub hh
  rw [mul_zero,sub_zero] at hl
  have hb' : c ≤ (β*w)^2 * intensity w β k (realPol (direction k)) := by
    apply le_of_tendsto_of_tendsto hl ht
    filter_upwards with n
    rw [Pi.zero_apply,card_box,Nat.cast_pow,Nat.cast_add,Nat.cast_one,← mul_div_assoc ((β*w)^2),
      le_div_iff₀ (by positivity)]
    apply le_trans _ (finite_longitudinal hw hb hr he hk 0 n)
    unfold c
    exact le_of_eq (by field_simp)
  unfold c bulkFee at hb'
  rw [coefficient]
  apply le_of_mul_le_mul_left _ (mul_pos hb hw)
  rw [mul_sub,mul_sub,mul_one,mul_div_cancel₀ _ (mul_pos hb hw).ne']
  linarith only [hb']

theorem susceptibility_lower (hw : 0 < w) (hb : 0 < β) (hr : Small r) (he : π*r = rate w β) :
    1 - 73728 * curvature r / (β*w) ≤ susceptibility w β := by
  have hs : Tendsto Orientation.sq (𝓝[≠] (0:V)) (𝓝 0) := by
    simpa [length_sq] using length_limit.pow 2
  have ht := (tendsto_const_nhds (x := 1 - 73728*curvature r/(β*w))).sub (hs.const_mul 384)
  rw [mul_zero,sub_zero] at ht
  apply ge_of_tendsto (susceptibility_limit hw hb)
  apply Eventually.of_forall
  intro n
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,eventually_near w β n] with k hk h
  exact (coefficient_lower hw hb hr he hk).trans (le_csSup ⟨_,near_above hw hb n⟩ h)

end Melting.Fine.Strain

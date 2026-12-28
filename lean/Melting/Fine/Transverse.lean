import Melting.Fine.BoxLimit
import Melting.Fine.AiryWave

/-! The transverse component is bounded by a constant times |k|²/β
at every temperature. No limit of the free projection is needed. -/
noncomputable section
open Orientation Real Finset
open Melting.Upper.Block
namespace Melting.Fine

variable {p q : ℝ → ℝ} {Λ : Region} {w β : ℝ} {k e : V}

private lemma edges_le (Λ : Region) : (edges Λ).card ≤ 6*Λ.card := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun (x : T) (_ : x ∈ Λ) => (card_stars x).1)).trans
  simp [mul_comm]

private lemma airy_finite (χ : T → ℝ) (X : BondArray Λ) :
    chargeRow Λ (airyField χ) X =
      -∑ e ∈ edges Λ, airyStress χ e * P (extendB Λ X) e := by
  have hx : Function.HasFiniteSupport (extendB Λ X) :=
    (edges Λ).finite_toSet.subset fun e he => by_contra fun hm => he (inactive X e hm)
  have hh := airy_pairing χ _ hx (-curl (extendB Λ X)) (by simp)
  rw [finsum_eq_sum_of_support_subset _ (s := faces Λ),
    finsum_eq_sum_of_support_subset _ (s := edges Λ)] at hh
  · exact hh
  · exact fun e he => by_contra fun hn => he (by simp [P,inactive X _ hn,dot])
  · exact fun f hf => by_contra fun hn => hf (by
      simp [inactive_curl _ (inactive X) f hn,dot])

private lemma airy_bound (hp : Profile p q) (k : V) (X : BondArray Λ) :
    chargeRow Λ (airyField (profileAt p k)) X ^ 2 ≤
      (768 * Λ.card * Orientation.sq k ^ 2) * (∑ i ∈ edges Λ, P (extendB Λ X) i ^ 2) := by
  rw [airy_finite,neg_sq]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  apply (sum_le_sum (fun i (_ : i ∈ edges Λ) => hp.stress k i)).trans
  rw [sum_const,nsmul_eq_mul]
  have hc : ((edges Λ).card:ℝ) ≤ 6*Λ.card := by exact_mod_cast edges_le Λ
  exact (mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ 128 * Orientation.sq k ^ 2)).trans_eq (by ring)

private lemma remainder_bound (hp : Profile p q) (k : V) (X : BondArray Λ) :
    chargeRow Λ (fun f => airyField (profileAt p k) f - phaseAt q k f • J k) X ^ 2 ≤
      (96 * Λ.card * Orientation.sq k ^ 2) *
        (∑ f ∈ faces Λ, Orientation.sq (curl (extendB Λ X) f)) := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (f := fun _ => 16 * Orientation.sq k ^ 2) (g := fun f => Orientation.sq
      (curl (extendB Λ X) f)) (r := fun f =>
        dot (airyField (profileAt p k) f - phaseAt q k f • J k) (-curl (extendB Λ X) f))
    (fun _ _ => by positivity) (fun _ _ => sq_nonneg' _) ?_ |>.trans
  · apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg' _)
    rw [sum_const,nsmul_eq_mul]
    have hc : ((faces Λ).card:ℝ) ≤ 6*Λ.card := by exact_mod_cast card_faces_le Λ
    exact (mul_le_mul_of_nonneg_right hc (by positivity :
      0 ≤ 16 * Orientation.sq k ^ 2)).trans_eq (by ring)
  · intro f _
    apply (sq_dot_le _ _).trans
    simpa [Orientation.sq,dot] using mul_le_mul_of_nonneg_right (hp.approx k f)
      (sq_nonneg' (-curl (extendB Λ X) f))

def planeTest (q : ℝ → ℝ) (k e : V) := fun f => phaseAt q k f • e

lemma perp_scale (he : Orientation.sq e = 1) (ho : dot e k = 0) :
    ∃ t : ℝ, J k = t • e ∧ t^2 = Orientation.sq k := by
  refine ⟨dot e (J k),?_,?_⟩
  · have h := orthogonal_projection e (J k)
    have hd : dot (J e) (J k) = 0 := by simpa [J,dot,add_comm] using ho
    rwa [he,hd,zero_smul,add_zero,one_smul,eq_comm] at h
  · rw [← one_mul (Orientation.sq k),← he]
    unfold Orientation.sq
    simp [dot,J] at ho ⊢
    linear_combination - (congrArg (fun t => t^2) ho)

lemma transverse_row (hp : Profile p q) (he : Orientation.sq e = 1)
    (ho : dot e k = 0) (hk : k ≠ 0) (X : BondArray Λ) :
    chargeRow Λ (planeTest q k e) X ^ 2 ≤
      1536 * Λ.card * Orientation.sq k * quad Λ (extendB Λ X) := by
  obtain ⟨t,ht,ht'⟩ := perp_scale he ho
  have h₀ := airy_bound hp k X
  have h₁ := remainder_bound hp k X
  let A := chargeRow Λ (airyField (profileAt p k)) X
  let B := chargeRow Λ (fun f => airyField (profileAt p k) f - phaseAt q k f • J k) X
  have heq : t * chargeRow Λ (planeTest q k e) X = A - B := by
    simp only [A,B,chargeRow,LinearMap.coe_mk,AddHom.coe_mk,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro f _
    simp [ht,planeTest,dot]; ring
  have hh : Orientation.sq k * chargeRow Λ (planeTest q k e) X ^ 2 ≤ 2*A^2 + 2*B^2 := by
    rw [← ht',← mul_pow,heq]
    linarith only [sq_nonneg (A+B)]
  have hk' : 0 < Orientation.sq k := lt_of_le_of_ne (sq_nonneg' _) (Ne.symm (mt sq_eq_zero.mp hk))
  apply le_of_mul_le_mul_left _ hk'
  apply hh.trans
  unfold A B quad
  have ht₀ : 0 ≤ Λ.card * Orientation.sq k ^ 2 *
      (∑ f ∈ faces Λ, Orientation.sq (curl (extendB Λ X) f)) :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg' _)
  linarith only [h₀,h₁,ht₀]

def transConst (w : ℝ) := 1536 / min (1/2) w

lemma transConst_pos (hw : 0 < w) : 0 < transConst w := by unfold transConst; positivity

lemma transverse_moment (hw : 0 < w) (hb : 0 < β)
    (hp : Profile p q) (he : Orientation.sq e = 1) (ho : dot e k = 0) (hk : k ≠ 0) :
    moment Λ w β (planeTest q k e) ≤ transConst w * Orientation.sq k / β * Λ.card / 2 := by
  have hc := transConst_pos hw
  have hs := sq_nonneg' k
  apply moment_le hw hb _ (by positivity)
  intro X
  have hh : β * min (1/2) w * quad Λ (extendB Λ X) ≤
      ‖elasticRows Λ w β (extendB Λ X)‖^2 := by
    rw [elastic_norm Λ hw hb,quad,mul_add]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
      simpa only [← div_eq_mul_one_div] using mul_le_mul_of_nonneg_left
        (min_le_left ((1:ℝ)/2) w) hb.le
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le)
        (sum_nonneg fun _ _ => sq_nonneg' _)
  apply (transverse_row hp he ho hk X).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ transConst w * Orientation.sq k / β * Λ.card))
  have h : 0 < min (1/2) w := by positivity
  unfold transConst
  exact le_of_eq (by field_simp)

def realPol (e : V) : Pol := fun i => coord e i

lemma transverse_power (hw : 0 < w) (hb : 0 < β) (he : Orientation.sq e = 1)
    (ho : dot e k = 0) (hk : k ≠ 0) (Λ : Region) :
    power w β k (realPol e) Λ ≤ transConst w * Orientation.sq k / β * Λ.card := by
  have hp : Profile sin cos := ⟨hasDerivAt_sin,abs_cos_sub_cos_le⟩
  have hq : Profile (fun x => -cos x) sin :=
    ⟨fun x => by
      have h := (hasDerivAt_cos x).neg
      rw [neg_neg] at h
      exact h,abs_sin_sub_sin_le⟩
  have hr : polField k (realPol e) Complex.re = planeTest cos k e := by
    funext f; ext <;>
      simp [polField,realPol,coord,planeTest,phaseAt,Orientation.wave,Upper.phase_re,mul_comm]
  have hi : polField k (realPol e) Complex.im = planeTest sin k e := by
    funext f; ext <;>
      simp [polField,realPol,coord,planeTest,phaseAt,Orientation.wave,Upper.phase_im,mul_comm]
  rw [power,avg,gibbs_amp _ _ _ (admissible_quadratic hw) hb,hr,hi]
  exact (add_le_add (transverse_moment hw hb hp he ho hk)
    (transverse_moment hw hb hq he ho hk)).trans_eq (add_halves _)

lemma component_eq (hw : 0 < w) (hb : 0 < β) (k e : V) :
    component (bulkSpectrum w β k) e = (intensity w β k (realPol e) : ℂ) := by
  simpa [component,form,realPol] using form_bulk hw hb k (realPol e)

theorem transverse (hw : 0 < w) (hb : 0 < β) (k : V) :
    Transverse (transConst w) β (bulkSpectrum w β k) k := by
  intro e he ho
  by_cases hk : k = 0
  · simp [hk,bulk_zero hw hb,component]
  rw [component_eq hw hb,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (intensity_bounds hw hb _ _).1]
  apply le_of_tendsto (intensity_limit hw hb k (realPol e) 0)
  exact Filter.Eventually.of_forall fun n => (div_le_iff₀
    (by exact_mod_cast card_pos.mpr (box_valid 0 n).1 : (0:ℝ) < (box 0 n).card)).mpr
      (transverse_power hw hb he ho hk _)

end Melting.Fine

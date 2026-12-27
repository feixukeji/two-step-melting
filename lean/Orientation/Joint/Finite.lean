import Orientation.Temperature
import Orientation.Waves
import Orientation.Position
import Orientation.Response
import Orientation.PositionUpper

/-! Simultaneous constants in the finite-volume part of Theorem1. -/
noncomputable section
open Real
namespace Orientation

def LipConcentration : Prop :=
  ∃ a A T : ℝ, 0 < a ∧ 0 < A ∧ 0 < T ∧
    ∀ w₀ w, admissibleCore w₀ w → ∀ β : ℝ, T ≤ min 1 w₀ * β →
    ∀ Λ : Region, Λ.Nonempty →
      LipVariance Λ (gibbs Λ w β) (A * exp (-a * min 1 w₀ * β))

def WrappedConcentration : Prop :=
  ∃ K C₀ : ℝ, 0 < K ∧ 0 < C₀ ∧
    ∀ w₀ w, admissibleCore w₀ w → let l := min 1 w₀
    ∀ β : ℝ, C₀ * l⁻¹ * log (2/l) ≤ β →
    ∀ Λ : Region, Λ.Nonempty → WrappedJoint Λ (gibbs Λ w β) K β

def FiniteVolume : Prop :=
  ∃ C₀ C c : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < c ∧
  ∃ K : Prefactor, (∀ δ v, 0 < K δ v) ∧
  ∀ w₀ : ℝ, ∀ w : Core, admissibleCore w₀ w →
  let l := min 1 w₀
  ∀ β : ℝ, C₀ * l⁻¹ * log (2/l) ≤ β →
  let ε := C * exp (-c*l*β)
  ∀ Λ : Region, Λ.Nonempty →
    let E := gibbs Λ w β
    Normalized Λ w β ∧ EdgeBound E C β ∧ OrientationBound E C β ∧
    ChargeBound E ε ∧ SpectrumBound Λ E C ε ∧
    PositionBound E C c β K (clearance Λ) ∧ Response Λ w β C ε

private lemma position_both {w₀ β K C c : ℝ} {w : Core} {Λ : Region}
    (hw : admissibleCore w₀ w) (hb : 1 ≤ β) (hK : 1024 * K ≤ C)
    (hc : c ≤ 1/600) (hj : WrappedJoint Λ (gibbs Λ w β) K β) :
    PositionBound (gibbs Λ w β) C c β upperK (clearance Λ) := by
  intro v hv hn x y hr
  have hp : 0 ≤ β := by linarith
  have hbase : 1 ≤ 2 + radius x y := by linarith
  refine ⟨le_trans (rpow_le_rpow_of_exponent_le hbase ?_) (position_lower hj x y hv),?_⟩
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg hK) (sq_nonneg' _)) hp
  intro δ hd hcl
  apply (position_upper hw hb hv hn hr hd hcl).trans
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hbase
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg hc)
      (sq_nonneg' _)) hp)) (exp_nonneg _)

theorem finite_volume_of_bounds (ha : Concentration) (hl : LipConcentration)
    (hwra : WrappedConcentration) : FiniteVolume := by
  obtain ⟨D,B,b,hD,hB,hb,hord⟩ := finite_of_concentration ha
  obtain ⟨a,A,T,ha',hA,_,hlip⟩ := hl
  obtain ⟨K,H,hK,_,hwrap⟩ := hwra
  obtain ⟨R,_,htemp⟩ := beta_threshold a 1 (max 1 T) ha' zero_lt_one
  let C₀ := max D (max H R)
  let C := max B (max A (max (1024*K) 2268))
  let c := min b (min a (1/600))
  have h₁ : B ≤ C := le_max_left _ _
  have h₂ : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : max (1024*K) 2268 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have h₄ : 2268 ≤ C := (le_max_right _ _).trans h₃
  have hp := hB.trans_le h₁
  refine ⟨C₀,C,c,hD.trans_le (le_max_left _ _),hp,
    lt_min hb (lt_min ha' (by norm_num)),upperK,fun _ _ => exp_pos _,?_⟩
  intro w₀ w hw l β ht ε Λ hn E
  have hpos : 0 < l := lt_min zero_lt_one hw.1
  have hle : l ≤ 1 := min_le_left _ _
  have hlog : 0 ≤ log (2/l) := log_nonneg ((le_div_iff₀ hpos).mpr (by linarith))
  have th (r : ℝ) (h : r ≤ C₀) : r * l⁻¹ * log (2/l) ≤ β :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) hlog).trans ht
  obtain ⟨hpβ,hT,_⟩ := htemp l β hpos hle (th R ((le_max_right _ _).trans (le_max_right _ _)))
  have hβ : 1 ≤ β := ((le_max_left _ _).trans hT).trans (mul_le_of_le_one_left hpβ.le hle)
  obtain ⟨hnorm,he,ho,hq⟩ := hord w₀ w hw β (th D (le_max_left _ _)) Λ hn
  have hw' := hwrap w₀ w hw β (th H ((le_max_left _ _).trans (le_max_right _ _))) Λ hn
  have hr (d q : ℝ) (hd : c ≤ d) (hq' : 0 ≤ q) (hqc : q ≤ C) :
      q * exp (-d*l*β) ≤ ε :=
    mul_le_mul hqc (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg hd) hpos.le) hpβ.le)) (exp_nonneg _) hp.le
  have hε : 0 ≤ ε := mul_nonneg hp.le (exp_nonneg _)
  have hL : LipVariance Λ E ε := by
    intro g L hL hg
    apply (hlip w₀ w hw β ((le_max_right _ _).trans hT) Λ hn g L hL hg).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hr a A ((min_le_right _ _).trans (min_le_left _ _)) hA.le h₂) (by positivity)) hL
  have hd := div_le_div_of_nonneg_right h₁ hpβ.le
  refine ⟨hnorm,?_,?_,?_,?_,position_both hw hβ ((le_max_left _ _).trans h₃)
    ((min_le_right _ _).trans (min_le_right _ _)) hw',?_⟩
  · intro S G
    exact (he S G).trans (mul_le_mul_of_nonneg_right hd (Finset.sum_nonneg fun _ _ => sq_nonneg' _))
  · intro x y
    obtain ⟨hx,hy,hxy⟩ := ho x y
    exact ⟨hx.trans hd,(sub_le_sub_left hd _).trans hy,(sub_le_sub_left hd _).trans hxy⟩
  · intro S g
    exact (hq S g).trans (mul_le_mul_of_nonneg_right (hr b B (min_le_left _ _) hB.le h₁)
      (finsum_nonneg fun _ => sq_nonneg' _))
  · intro k ξ
    obtain ⟨hz,hp',hu⟩ := spectrum_of_lip hw hpβ hn hε hL k ξ
    exact ⟨hz,hp',hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : 12 ≤ C) hε) (sq_nonneg' _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩
  · intro F
    obtain ⟨hf,hg,hu⟩ := response_of_lip Λ hw hpβ hn hε hL F
    have hs : 0 ≤ symSq F := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact ⟨hf,hg,hu.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₄ hpβ.le) hε) hs)⟩

end Orientation

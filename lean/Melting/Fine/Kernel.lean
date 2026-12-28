import Melting.StatementFine
import Melting.Upper.BlockTest
import Orientation.Waves
import Orientation.Variance

/-! The two-copy inequality gives a positive definite kernel for the
deficit in a second moment. It can be restricted to several disjoint
copies of a smaller box at the same time. -/
noncomputable section
open Orientation MeasureTheory Real Finset
open Melting.Upper Melting.Upper.Block
namespace Melting.Fine

variable {w β : ℝ} {Λ : Region}

abbrev law (Λ : Region) (w β : ℝ) := density Λ (quadratic w) β 0 0 0
abbrev state (Λ : Region) := fill Λ 0
abbrev avg (Λ : Region) (w β : ℝ) := gibbs Λ (quadratic w) β

lemma original_law_eq (Λ : Region) (hw : 0 < w) (hb : 0 < β) :
    gauss (H₀ (β*w) β) = law Λ w β := by
  funext x
  rw [original_weight (mul_pos hb hw) hb,mul_div_cancel_left₀ _ hb.ne']

def chargeRow (Λ : Region) (h : Face → V) : BondArray Λ →ₗ[ℝ] ℝ where
  toFun X := ∑ f ∈ faces Λ, dot (h f) (-(curlRow Λ f X))
  map_add' X Y := by
    rw [← sum_add_distrib]
    apply sum_congr rfl; intros; simp [dot]; ring
  map_smul' t X := by
    rw [RingHom.id_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl; intros; simp [dot]; ring

lemma chargeRow_eq (h : Face → V) (p : Sample Λ) :
    chargeRow Λ h (bondsAt Λ p) = faceTest (faces Λ) h (state Λ p) := by
  simp [chargeRow,curlRow,extendB_bonds,sampleB,curl_B,faceTest,state]

def moment (Λ : Region) (w β : ℝ) (h : Face → V) :=
  avg Λ w β (fun z => faceTest (faces Λ) h z ^ 2)

lemma face_kernel (hw : 0 < w) (hb : 0 < β) (h : Face → V)
    {I : Type} [Fintype I] (x : I → Sample Λ) :
    0 ≤ ∑ i, ∑ j, law Λ w β (x i - x j) *
      (moment Λ w β h - faceTest (faces Λ) h (state Λ (x i - x j)) ^ 2) := by
  let L := (chargeRow Λ h).toAddMonoidHom.comp (bondsAt Λ)
  let D := law Λ w β
  let A := moment Λ w β h
  let Z := mass Λ (quadratic w) β 0 0 0
  let f := fun z => D z * (A - (L z)^2)
  have hz : 0 < Z := mass_pos Λ 0 0 0 (admissible_quadratic hw) hb
    (vacuum_allowed (admissible_quadratic hw))
  have he (p) : L p = faceTest (faces Λ) h (state Λ p) := chargeRow_eq _ _
  have hd : gauss (H₀ (β*w) β) = D := original_law_eq _ hw hb
  have hq := original_law Λ (mul_pos hb hw) hb
  have hi : Integrable (fun z => D z * (L z)^2) (reference Λ) := by
    simp_rw [he]
    exact (Controlled.face _ _).moment (admissible_quadratic hw) hb 0 0 2
  have hi₀ : Integrable D (reference Λ) := hd ▸ hq.integrable
  have hg (m) (hm : m ∈ (gauge Λ).range) : L m = 0 := by
    change chargeRow Λ h (bondsAt Λ m) = _
    rw [(bonds_readable _).1 _ hm,map_zero]
  have ht : Restrict.Test (reference Λ) (gauge Λ).range f := by
    constructor
    · simp only [f,mul_sub]
      exact (hi₀.mul_const _).sub hi
    · intro m hm z
      simp only [f,← hd,gauss,hq.gauge m hm,map_add,hg _ hm,zero_add]
    · intro z
      simp only [f,D,law,density_inv (admissible_quadratic hw),map_neg,neg_sq]
    · intro F hm hf
      have hc : Character (gauge Λ).range F :=
        ⟨hm,fun m h => ⟨0,by simp [hf _ h]⟩⟩
      have hh := covariance_square (reference_law Λ) hq hc
        (L := L) ((bonds_readable Λ).2 (chargeRow Λ h)) hg (by rwa [hd])
      rw [hd] at hh
      have hid : Integrable (fun z => D z * Melting.wave F z) (reference Λ) :=
        hc.int_mul hi₀
      have hi' : Integrable (fun z => D z * Melting.wave F z * L z ^ 2) (reference Λ) := by
        simp_rw [mul_right_comm (D _) (Melting.wave _ _)]
        exact hc.int_mul hi
      have ha : A = (∫ z, D z * L z ^ 2 ∂reference Λ) / Z := by simp_rw [he]; rfl
      have heq (z) : f z * cos (F z) =
          D z * Melting.wave F z * A - D z * Melting.wave F z * L z ^ 2 := by
        unfold f Melting.wave; ring
      simp_rw [heq]
      rw [integral_sub (hid.mul_const A) hi',integral_mul_const,ha,← mul_div_assoc,
        sub_nonneg,le_div_iff₀ hz,mul_comm _ Z]
      exact hh
  let Φ := fun X => exp (-original Λ (β*w) β X) * (A - chargeRow Λ h X ^ 2)
  have hΦ : Continuous Φ := by
    have := original_continuous Λ (β*w) β
    have := (chargeRow Λ h).continuous_of_finiteDimensional
    unfold Φ; fun_prop
  have hΦ' (p) : f p = Φ (bondsAt Λ p) := by unfold f; rw [← hd]; rfl
  have hh := (ht.compare (reference_law Λ) (bonds_readable Λ) hΦ hΦ' x 0).1
  simpa only [Orientation.Joint.waveSum,Pi.zero_apply,sub_self,cos_zero,mul_one,f,he] using hh

/-- Unnormalized with respect to volume. -/
def power (w β : ℝ) (k : V) (ξ : Pol) (Λ : Region) :=
  avg Λ w β (fun z => ‖amplitude k ξ Λ z‖^2)

theorem wave_kernel (hw : 0 < w) (hb : 0 < β) (k : V) (ξ : Pol)
    {I : Type} [Fintype I] (x : I → Sample Λ) :
    0 ≤ ∑ i, ∑ j, law Λ w β (x i - x j) *
      (power w β k ξ Λ - ‖amplitude k ξ Λ (state Λ (x i-x j))‖^2) := by
  have h := add_nonneg (face_kernel hw hb (polField k ξ Complex.re) x)
    (face_kernel hw hb (polField k ξ Complex.im) x)
  simp only [← sum_add_distrib,← mul_add,sub_add_sub_comm] at h
  simp only [power,avg,gibbs_amp Λ k ξ (admissible_quadratic hw) hb]
  simp only [complex_sq,amplitude_re,amplitude_im]
  exact h

end Melting.Fine

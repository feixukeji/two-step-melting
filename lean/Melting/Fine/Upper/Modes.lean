import Melting.Fine.Upper.Fourier

noncomputable section
open Orientation Real Finset MeasureTheory
open Melting.Upper.Block
open Melting.Upper (link)
open Melting.Hot (pref unitPhase phase_norm phase_add)
open scoped Classical
namespace Melting.Fine.Upper
variable {Λ : Region} {r : ℝ}

def test (F : Edge → V) (X : BondArray Λ) :=
  2*π * ∑ e : ↥(edges Λ), dot (F e) (Strain.coords (X e))
def gain (Λ : Region) (F U : Edge → V) := 2*π * ∑ e ∈ edges Λ, dot (F e) (U e)
def raw (r : ℝ) (U : Edge → V) (t : ℝ) (X : BondArray Λ) :=
  π*r * ∑ e : ↥(edges Λ), Strain.size (Strain.coords (X e) - t • U e)
def mass (r : ℝ) (U : Edge → V) (t : ℝ) (z : Sample Λ) :=
  exp (-raw r U t (bondsAt Λ z))
def probe (r : ℝ) (U F : Edge → V) (t : ℝ) (z : Sample Λ) :=
  (mass r U t z : ℂ) * phase (test F (bondsAt Λ z))
def factor (Λ : Region) (r : ℝ) := ((1 / r ^ (1/2:ℝ))^2)^(edges Λ).card
lemma factor_pos (Λ : Region) (hr : 0 < r) : 0 < factor Λ r := by unfold factor; positivity

def freq (Λ : Region) (U F : Edge → V) (j : Flow) :=
  gain Λ F U - phaseSum (edges Λ) (row U) j

lemma phase_split (u v : ℝ) : phase (u+v) = phase u * phase v := by
  simp [phase,add_mul,Complex.exp_add]
lemma phase_prod {I : Type} [Fintype I] (f : I → ℝ) :
    ∏ i, phase (f i) = phase (∑ i, f i) := by
  simp [phase,Complex.exp_sum,Complex.ofReal_sum,sum_mul]

lemma slip_eval (U F : Edge → V) (t : ℝ) (z : Disp Λ) (m : Slip Λ) :
    probe r U F t (m,z) = phase (t * gain Λ F U) * ∏ e : ↥(edges Λ),
      direct2 r (F e) (link z e - t • U e) (m e) := by
  unfold probe mass raw test direct2 gain
  rw [prod_mul_distrib,← Complex.ofReal_prod,← exp_sum,← mul_sum,Hot.multi_phase,
    mul_left_comm (phase _) (Complex.ofReal _),← neg_mul]
  congr 1
  · rw [neg_mul π r]
    congr 3
    apply sum_congr rfl
    intro e _
    rw [Strain.sample_coords]
    change Strain.size (link z e - cast (m e) - t • U e) =
      Strain.size (link z e - t • U e - cast (m e))
    rw [sub_right_comm]
  · change _ = _ * phase (2*π * _)
    rw [← phase_split,← sum_attach (edges Λ),← univ_eq_attach,mul_sum,mul_sum,mul_sum,
      mul_sum,← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun e _ => by
      rw [Strain.sample_coords]
      simp [cast,Strain.cast,dot]; ring

lemma slip_integral (hr : 0 < r) (hu : r ≤ π) (U F : Edge → V) (t : ℝ) (z : Disp Λ) :
    (∫ m : Slip Λ, probe r U F t (m,z) ∂Measure.count) =
      (factor Λ r : ℂ) * ∑' j : Slip Λ, (amp r F j : ℂ) * phase (t * freq Λ U F (spread j)) *
        unitPhase (mode (spread j) z) := by
  let X := fun e : Edge => link z e - t • U e
  let f := fun (e : ↥(edges Λ)) (n : T) => (coeff2 r (F e) n : ℂ)*unitPhase (pair n (X e))
  have hs (e) : Summable (f e) := by
    apply Summable.of_norm_bounded (coeff2_sum hr hu _)
    intro n
    rw [show f e n = _ from rfl,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (show 0 < coeff2 r (F e) n from exp_pos _)]
  simp_rw [slip_eval,integral_const_mul]
  rw [count_pi (↥(edges Λ)),integral_fintype_prod_eq_prod
    (fun e : ↥(edges Λ) => direct2 r (F e) (X e))]
  simp_rw [direct2_eval hr hu]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,pref_real hr,
    product_series f hs,mul_left_comm,factor,Complex.ofReal_pow,Complex.ofReal_pow,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro j
  unfold f amp
  rw [prod_mul_distrib,← Complex.ofReal_prod,Hot.multi_phase,mul_left_comm]
  rw [mul_assoc (Complex.ofReal _)]
  congr 1
  have he : 2*π*(∑ e : ↥(edges Λ), pair (j e) (X e)) =
      -(t*phaseSum (edges Λ) (row U) (spread j)) + 2*π*mode (spread j) z := by
    rw [phaseSum,mode,← sum_attach (edges Λ),← sum_attach (edges Λ),← univ_eq_attach,
      mul_sum,mul_sum,mul_sum,← sum_neg_distrib,← sum_add_distrib]
    exact sum_congr rfl fun e _ => by simp [X,spread,e.property,row,pair]; ring
  change phase _ * phase _ = phase _ * phase _
  rw [← phase_split,← phase_split,he,freq]
  congr 1; ring

lemma test_cont (Λ : Region) (F : Edge → V) :
    Continuous (fun z : Sample Λ => test F (bondsAt Λ z)) := by
  apply continuous_const.mul
  apply continuous_finsetSum
  intro e _
  have hc := Strain.coords.continuous_of_finiteDimensional.comp (cont_sampleB Λ e.val)
  exact (continuous_const.mul hc.fst).add (continuous_const.mul hc.snd)

lemma probe_int {U F : Edge → V} {t : ℝ}
    (hi : Integrable (mass r U t) (reference Λ)) :
    Integrable (probe r U F t) (reference Λ) := by
  have ht := test_cont Λ F
  refine hi.norm.mono' (hi.ofReal.aestronglyMeasurable.mul
    (show Continuous (fun z : Sample Λ => phase (test F (bondsAt Λ z))) by
      unfold phase; fun_prop).aestronglyMeasurable) ?_
  filter_upwards with z
  simp [probe,phase,Complex.norm_exp]

lemma mode_int (hr : 0 < r) (hu : r ≤ π) (U F : Edge → V) (t : ℝ)
    (hi : Integrable (mass r U t) (reference Λ)) :
    (∫ z, mass r U t z * cos (test F (bondsAt Λ z)) ∂reference Λ) =
      factor Λ r * ∑' j : Slip Λ, entry Λ (shifted (edges Λ) (π/r) F) (spread j) *
        cos (t*freq Λ U F (spread j)) := by
  let f := fun (j : Slip Λ) (z : Disp Λ) => (amp r F j : ℂ) *
    phase (t * freq Λ U F (spread j)) * unitPhase (mode (spread j) z)
  have hm (j) : Continuous (f j) := by
    have hz (x : T) : Continuous (fun z : Disp Λ => zeroExtend z x) := by
      unfold zeroExtend; split <;> fun_prop
    unfold f Hot.unitPhase mode pair link
    fun_prop
  have he (j z) : ‖f j z‖ = amp r F j := by
    rw [show f j z = _ from rfl,norm_mul,phase_norm,mul_one,norm_mul,Melting.Upper.phase_norm,
      mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (amp_nn _ _ _)]
  have hf (j) : IntegrableOn (f j) (cell Λ) :=
    Integrable.of_bound (hm j).aestronglyMeasurable _ (.of_forall fun z => (he j z).le)
  have hs : Summable (fun j => ∫ z in cell Λ, ‖f j z‖) := by
    simp only [he,integral_const,Measure.real,Measure.restrict_apply_univ,volume_cell,
      ENNReal.toReal_one,one_smul]; exact amp_sum hr hu _
  have hx := probe_int (F := F) hi
  have h₁ : (∫ z, mass r U t z * cos (test F (bondsAt Λ z)) ∂reference Λ) =
      (∫ z, probe r U F t z ∂reference Λ).re := by
    simpa [probe,phase,Complex.exp_re] using integral_re hx
  rw [h₁,reference,integral_prod_symm _ hx]
  simp_rw [slip_integral hr hu,integral_const_mul]
  rw [← integral_tsum_of_summable_integral_norm hf hs,Complex.re_ofReal_mul,
    Complex.re_tsum (by
      apply Summable.of_norm_bounded hs
      exact fun j => norm_integral_le_integral_norm _)]
  congr 1
  apply tsum_congr
  intro j
  unfold f
  rw [integral_const_mul,annihilate,amp_eq]
  simp only [entry,Allowed,and_iff_right (spread_out j)]
  split <;> simp [phase,Complex.exp_re]

end Melting.Fine.Upper

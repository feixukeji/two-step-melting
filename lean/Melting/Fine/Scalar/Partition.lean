import Melting.Fine.Scalar.Unpin
import Melting.Fine.Scalar.Isotropy
import Melting.Fine.Upper.Modes

/-! Application of scalar Gaussian convolution to the original
unrestricted box partition function, for arbitrary translated bonds. -/
noncomputable section
open Orientation Finset Real MeasureTheory Melting.Upper.Block
namespace Melting.Fine.Scalar

variable {Λ : Region} {w β r : ℝ}

abbrev action (Λ : Region) (w β : ℝ) := original Λ (β*w) β
def diag (Λ : Region) (r : ℝ) : QuadraticForm ℝ (BondArray Λ) :=
  (π*r) • ∑ i : ↥(edges Λ), vSq.comp (Strain.coords.comp (LinearMap.proj i))

lemma diag_eval (x : BondArray Λ) (r : ℝ) :
    diag Λ r x = π*r*∑ i, Strain.size (Strain.coords (x i)) := by
  simp [diag,vSq_eval,Strain.size,Orientation.sq,dot,pow_two]

lemma definite (Λ : Region) (hw : 0 < w) (hb : 0 < β) : (action Λ w β).PosDef := by
  intro x hx
  by_contra! hh
  have he : 0 ≤ elasticSq Λ x := by rw [elastic_eval]; positivity
  have hc : 0 ≤ curlSq Λ x := by rw [curl_eval]; exact sum_nonneg fun _ _ => sq_nonneg' _
  rw [action,original_eval] at hh
  have hp : elasticSq Λ x = 0 := by
    by_contra hn
    exact hh.not_gt (add_pos_of_pos_of_nonneg (mul_pos (by positivity)
      (lt_of_le_of_ne he (Ne.symm hn))) (mul_nonneg (by positivity) hc))
  have hq : curlSq Λ x = 0 := by
    by_contra hn
    exact hh.not_gt (add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) he)
      (mul_pos (by positivity) (lt_of_le_of_ne hc (Ne.symm hn))))
  rw [elastic_eval,sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hp
  rw [curl_eval,sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg' _)] at hq
  have hz : extendB Λ x = 0 := by
    apply rigid (edges Λ) _ (inactive x)
    · intro e
      by_cases h : e ∈ edges Λ
      · exact sq_eq_zero_iff.mp (hp e h)
      simp [P,dot,inactive x e h]
    · intro f
      by_cases h : f ∈ faces Λ
      · exact sq_eq_zero.mp (hq f h)
      exact inactive_curl _ (inactive x) f h
  apply hx; funext i
  simpa [extendB_apply,i.prop] using congrFun hz i.val

lemma dominates (Λ : Region) (hw : 0 < w) (hb : 0 < β) (hr : Strain.rate w β ≤ π*r)
    (x : BondArray Λ) : action Λ w β x ≤ diag Λ r x := by
  have h := Strain.comparison hw hb 0 (x,0)
  rw [Strain.source_eval,Strain.target_eval] at h
  simp only [zero_smul,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    mul_zero,add_zero] at h
  rw [action,original_eval,diag_eval]
  exact h.trans (mul_le_mul_of_nonneg_right hr (sum_nonneg fun _ _ => Strain.size_nonneg _))

lemma diagonal_pos (Λ : Region) (hw : 0 < w) (hb : 0 < β) (hr : Strain.rate w β ≤ π*r) :
    (diag Λ r).PosDef := fun x hx => (definite Λ hw hb x hx).trans_le (dominates Λ hw hb hr x)

lemma measurable_bonds (Λ : Region) : Measurable (bondsAt Λ) :=
  Measurable.of_eval fun i => (cont_sampleB Λ i).measurable

lemma shifted_int (hw : 0 < w) (hb : 0 < β) (v : BondArray Λ) :
    Integrable (Strain.wt (bondsAt Λ) (action Λ w β) v) (reference Λ) := by
  let P := action Λ w β
  have hp := definite Λ hw hb
  have hi := (original_law Λ (mul_pos (half_pos hb) hw) (half_pos hb)).integrable
  have hm := (original_continuous Λ (β*w) β).measurable.comp ((measurable_bonds Λ).add
    (measurable_const (a := v)))
  apply (hi.const_mul (exp (P v))).mono' hm.neg.exp.aestronglyMeasurable
  filter_upwards with z
  change ‖exp (-P (bondsAt Λ z+v))‖ ≤ exp (P v) *
    exp (-original Λ (β/2*w) (β/2) (bondsAt Λ z))
  have he (x : BondArray Λ) : original Λ (β/2*w) (β/2) x = P x / 2 := by
    rw [original_eval]; unfold P action; rw [original_eval]; ring
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),← exp_add,he,exp_le_exp]
  let x := bondsAt Λ z
  have hq : P x + P (x+2 • v) = 2*P (x+v)+2*P v := by
    have hc := P.map_add_add_add_map x v v
    rw [two_smul]
    have hd : P (v+v) = 4*P v := by rw [P.map_add_self]; simp
    rw [hd,add_comm v x] at hc
    rw [← add_assoc]; linarith only [hc]
  linarith only [hq,show 0 ≤ P (x+2 • v) from hp.nonneg _]

def offsets (v : BondArray Λ) (e : Edge) := Strain.coords (extendB Λ v e)
def freq (Λ : Region) (j : Slip Λ) : BondArray Λ →ₗ[ℝ] ℝ where
  toFun v := Upper.phaseSum (edges Λ) (Upper.row (offsets v)) (Upper.spread j)
  map_add' v w := by
    rw [Upper.phaseSum,Upper.phaseSum,Upper.phaseSum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by simp [Upper.row,offsets,Upper.pair]; ring
  map_smul' a v := by
    rw [RingHom.id_apply,smul_eq_mul,Upper.phaseSum,Upper.phaseSum,mul_sum]
    exact sum_congr rfl fun _ _ => by simp [Upper.row,offsets,Upper.pair]; ring

def coeffs (Λ : Region) (r : ℝ) (j : Slip Λ) :=
  Upper.entry Λ (Upper.wt (edges Λ) (π/r)) (Upper.spread j)
lemma summable_coeffs (Λ : Region) (hr : 0 < r) (hu : r ≤ π) : Summable (coeffs Λ r) := by
  have h := Upper.entry_sum (Λ := Λ) hr hu 0
  rw [Upper.shifted_zero] at h
  exact h.comp_injective (Upper.spread_inj Λ)

lemma initial_expansion (Λ : Region) (hw : 0 < w) (hb : 0 < β) (hr : 0 < r) (hu : r ≤ π)
    (hc : Strain.rate w β ≤ π*r) :
    expansion (reference Λ) (bondsAt Λ) (diag Λ r) (coeffs Λ r) (freq Λ) := by
  refine ⟨Upper.factor Λ r,Upper.factor_pos Λ hr,fun v => ?_⟩
  have he : Strain.wt (bondsAt Λ) (diag Λ r) v = Upper.mass r (offsets v) (-1) := by
    funext z
    rw [Strain.wt,diag_eval,Upper.mass,Upper.raw]
    simp [offsets,extendB_apply]
  have hi := Strain.wt_mono (measurable_bonds Λ) (dominates Λ hw hb hc) (shifted_int hw hb v)
  rw [he] at hi
  have hh := Upper.mode_int hr hu (offsets v) 0 (-1) hi
  rw [Strain.part,he]
  simpa [waves,coeffs,freq,Upper.test,Upper.shifted_zero,Upper.freq,Upper.gain,dot] using hh

theorem partition_expansion (Λ : Region) (hw : 0 < w) (hb : 0 < β)
    (hr : 0 < r) (hu : r ≤ π) (hc : Strain.rate w β ≤ π*r) :
    expansion (reference Λ) (bondsAt Λ) (action Λ w β)
      (fun j => coeffs Λ r j * damping (definite Λ hw hb) (diagonal_pos Λ hw hb hc) (freq Λ j))
      (freq Λ) :=
  unpin (measurable_bonds Λ) _ _ (dominates Λ hw hb hc) (shifted_int hw hb)
    (summable_coeffs Λ hr hu) (initial_expansion Λ hw hb hr hu hc)

end Melting.Fine.Scalar

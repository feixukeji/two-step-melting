import Melting.Fine.Scalar.Torus
import Melting.Fine.Scalar.Physical

/-! The translated partition function is the exponential of a sum of
connected terms. A different gradient may be subtracted on each term. -/
noncomputable section
open Orientation Finset Real MeasureTheory Melting.Upper.Block
open Melting.Fine.Upper (SetE Connected parts part_mem)
open Melting.Upper (link)
open scoped Classical
namespace Melting.Fine.Scalar.Gas

variable {Λ : Region} {r w β L : ℝ}

def realCoeff (Λ : Region) (r : ℝ) (A : SetE) (X : Edge → V) :=
  (coefficient (W Λ r X 0) A).re

theorem log_sum (h : Thin r L) (Λ : Region) (X : Edge → V) :
    (∑ A ∈ parts (edges Λ), realCoeff Λ r A X) = log (series (W Λ r X 0) (edges Λ)).re := by
  have he : (∑ A ∈ (edges Λ).powerset, realCoeff Λ r A X) =
      (lg (W Λ r X 0) (edges Λ)).re := by
    rw [← invert (edges Λ) (lg (W Λ r X 0)),Complex.re_sum]; rfl
  rw [h.real_lg,Complex.ofReal_re] at he
  apply Eq.trans _ he
  apply sum_subset (filter_subset _ _)
  intro A ha hn
  have hd : ¬Connected A := fun hc => hn (mem_filter.mpr ⟨ha,hc⟩)
  rw [realCoeff,disconnected ((W_sparse h _ _ _ (fun _ _ => by simp)).main h.big)
    (fun D _ => h.real_good _ _ D) hd,Complex.zero_re]

lemma bond_product (r : ℝ) (v : BondArray Λ) (z : Sample Λ) :
    Strain.wt (bondsAt Λ) (diag Λ r) v z =
      ∏ i : ↥(edges Λ), Strain.atom (π*r) (link z.2 i + offsets v i) (z.1 i) := by
  rw [Strain.wt,diag_eval,← neg_mul,mul_sum,exp_sum]
  apply prod_congr rfl
  intro i _
  have he : Strain.coords ((bondsAt Λ z + v) i) =
      link z.2 i + offsets v i - Strain.cast (z.1 i) := by
    rw [Pi.add_apply,map_add,Strain.sample_coords z.1 z.2 i]
    simp [offsets,extendB_apply,i.prop,sub_add_eq_add_sub]
  rw [he,Strain.size,Strain.atom]
  rfl

lemma site_product (h : Thin r L) (v : BondArray Λ) (z : Disp Λ) :
    (∫ m : Slip Λ, Strain.wt (bondsAt Λ) (diag Λ r) v (m,z) ∂Measure.count) =
    Upper.factor Λ r * ∏ e ∈ edges Λ,
      Strain.kernel (π*r) (link z e + offsets v e) / (1 / r^(1/2:ℝ))^2 := by
  simp_rw [bond_product]
  have hr := h.pos
  rw [count_pi ↥(edges Λ),integral_fintype_prod_eq_prod
    (fun i : ↥(edges Λ) => Strain.atom (π*r) (link z i + offsets v i))]
  simp_rw [fun x => count_eq (integrable_count_iff.mpr
    (Strain.atom_sum (mul_pos pi_pos hr) x).norm)]
  rw [prod_div_distrib,prod_const,Upper.factor,mul_div_cancel₀ _ (by positivity),
    prod_subtype (edges Λ) (fun _ => Iff.rfl)]
  rfl

lemma series_eq (h : Thin r L) (hw : 0 < w) (hb : 0 < β) (hc : Strain.rate w β ≤ π*r)
    (v : BondArray Λ) :
    (series (W Λ r (offsets v) 0) (edges Λ)).re = waves (coeffs Λ r) (freq Λ) v := by
  have hi := Strain.wt_mono (measurable_bonds Λ) (dominates Λ hw hb hc) (shifted_int hw hb v)
  have h₁ : Strain.part (reference Λ) (bondsAt Λ) (diag Λ r) v =
      Upper.factor Λ r * (series (W Λ r (offsets v) 0) (edges Λ)).re := by
    rw [Strain.part,reference,integral_prod_symm _ hi,h.real_series,Complex.ofReal_re]
    simp_rw [site_product h,integral_const_mul]
  have h₂ : Strain.wt (bondsAt Λ) (diag Λ r) v = Upper.mass r (offsets v) (-1) := by
    funext z
    rw [Strain.wt,diag_eval,Upper.mass,Upper.raw]
    simp [offsets,extendB_apply]
  have hr : r ≤ π := by linarith [h.scale,h.pos]
  have hu := Upper.mode_int h.pos hr (offsets v) 0 (-1) (h₂ ▸ hi)
  apply mul_left_cancel₀ (Upper.factor_pos Λ h.pos).ne'
  rw [← h₁,Strain.part,h₂]
  simpa [waves,coeffs,freq,Upper.test,Upper.shifted_zero,Upper.freq,Upper.gain,dot] using hu

theorem match_potential (h : Thin r L) (hw : 0 < w) (hb : 0 < β)
    (hc : Strain.rate w β ≤ π*r) (v : BondArray Λ) (U : SetE → Edge → V)
    (hu : ∀ A ∈ parts (edges Λ), ∃ z : Disp Λ, ∀ e ∈ A, link z e + U A e = offsets v e) :
    exp (∑ A ∈ parts (edges Λ), realCoeff Λ r A (U A)) = waves (coeffs Λ r) (freq Λ) v := by
  have hh (A) (ha : A ∈ parts (edges Λ)) :
      realCoeff Λ r A (U A) = realCoeff Λ r A (offsets v) := by
    obtain ⟨z,hz⟩ := hu A ha
    rw [realCoeff,coeff_congr h _ _ z hz]; rfl
  rw [sum_congr rfl hh,log_sum h,exp_log (h.real_good _ _ _).2,series_eq h hw hb hc]

end Melting.Fine.Scalar.Gas

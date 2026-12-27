import Melting.Upper.Prior

/-! Uniform real bound used to dominate the analytic translations. -/
noncomputable section
open Orientation MeasureTheory Real Finset
namespace Melting.Upper

lemma real_edge_sum {t : ℝ} (ht : 0 < t) (x : V) :
    (∫ i, ‖kernel t (liftR x) i‖ ∂Measure.count) ≤ 1 := by
  have hp := peak_pos ht
  have he := (theta_real ht x).2.div_const (peak t)
  rw [integral_countable (kernel_count ht _).1.norm]
  simp only [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul,kernel,
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,he.tsum_eq]
  exact (div_le_one hp).mpr (theta_le_peak ht x)

lemma real_kernel_sum {t : ℝ} (ht : 0 < t) (x : Edge → V) (S : Finset Edge) :
    (∫ i, ‖allKernels t (liftArray x) S i‖ ∂Measure.count) ≤ 1 := by
  have hc : (Measure.count : Measure (↥S → T)) =
      Measure.pi (fun _ : ↥S => (Measure.count : Measure T)) := by
    apply Measure.ext_of_singleton
    intro i; simp [Measure.pi_singleton]
  have he : allKernels t (liftArray x) S =
      fun i => ∏ e : ↥S, kernel t (liftR (x e)) (i e) := by
    funext i
    rw [allKernels,prod_subtype S (fun _ => Iff.rfl)]
    exact prod_congr rfl fun e _ => by simp [extend,e.prop,liftArray]
  rw [hc,he]
  simp_rw [norm_prod]
  rw [integral_fintype_prod_eq_prod (fun e : ↥S => fun j => ‖kernel t (liftR (x e)) j‖)]
  exact prod_le_one₀ (fun _ _ => integral_nonneg fun _ => norm_nonneg _) (fun _ _ => real_edge_sum ht _)

variable {Λ : Region} {κ t : ℝ}

lemma real_bare_bound (hk : 1 ≤ κ) (ht : 0 < t) (n : ℕ) (Y : BondArray Λ) (z : Disp Λ) :
    ‖∫ i : Slip Λ, bare Λ κ t n (liftArray Y) (i,z) ∂Measure.count‖ ≤
      peak t ^ (edges Λ).card := by
  let X := extend (edges Λ) Y
  let x := fun e => link z e-X e
  have hx : (fun e : ↥(edges Λ) => X e) = Y := by
    funext e; simp [X,extend,e.prop]
  have hw : noise z (liftArray X) = liftArray x := by
    funext e; simp [noise,x,liftArray]
  have hp := peak_pos ht
  rw [← integral_neg_eq_self (fun i => bare Λ κ t n (liftArray Y) (i,z))]
  have hh (i : Slip Λ) :
      ‖bare Λ κ t n (liftArray Y) (-i,z)‖ ≤
      peak t ^ (edges Λ).card * ‖allKernels t (liftArray x) (edges Λ) i‖ := by
    rw [bare,← hx,heat_sample ht,hw,norm_mul,peakFactor,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hp]
    apply mul_le_of_le_one_right (by positivity)
    rw [norm_prod]
    apply prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro f _
    rw [Complex.norm_real,Real.norm_eq_abs]
    have h := law_envelope hk le_rfl 0
    exact conv_le h.nonneg h.total _ _
  apply (norm_integral_le_of_norm_le
    ((kernels_count ht (liftArray x) (edges Λ)).1.norm.const_mul _)
    (Filter.Eventually.of_forall hh)).trans
  rw [integral_const_mul]
  exact mul_le_of_le_one_right (by positivity) (real_kernel_sum ht _ _)

lemma smoothed_bound (hk : 1 ≤ κ) (ht : 0 < t) (n : ℕ) (Y : BondArray Λ) :
    ‖smoothed Λ κ t n Y (fun _ => 1)‖ ≤ peak t ^ (edges Λ).card := by
  simp only [smoothed,one_mul]
  have h := norm_setIntegral_le_of_norm_le_const (s := cell Λ) (μ := volume)
    (by simp [volume_cell]) (fun z _ => real_bare_bound hk ht n Y z)
  simpa [Measure.real,volume_cell] using h

namespace Gaussian
def Wreal (κ t : ℝ) (n : ℕ) (Z : BondArray Λ) :=
  (smoothed Λ κ t n (D Z) (fun _ => 1)).re
def full (κ t : ℝ) (n : ℕ) (Z : BondArray Λ) := exp (-prior t Z)*Wreal κ t n Z

lemma full_ae (hk : 1 ≤ κ) (ht : 0 < t) (n : ℕ) (Λ : Region) :
    marginal (Λ := Λ) κ t n =ᵐ[volume] full κ t n := by
  filter_upwards [marginal_eq hk ht n Λ] with Z h
  simpa only [full,Wreal,Complex.ofReal_re,Complex.re_ofReal_mul] using congrArg Complex.re h

lemma full_integrable (hk : 1 ≤ κ) (ht : 0 < t) (n : ℕ) (Λ : Region) :
    Integrable (full (Λ := Λ) κ t n) :=
  (marginal_integrable Λ hk ht n).congr (full_ae hk ht n Λ)

lemma full_pos (hk : 1 ≤ κ) (ht : 0 < t) {n : ℕ} (hn : 0 < n) (Λ : Region) :
    0 < ∫ Z : BondArray Λ, full κ t n Z := by
  rw [← integral_congr_ae (full_ae hk ht n Λ)]
  exact marginal_pos _ hk ht hn

lemma Wreal_bound (hk : 1 ≤ κ) (ht : 0 < t) (n : ℕ) (Z : BondArray Λ) :
    Wreal κ t n Z ≤ peak t ^ (edges Λ).card :=
  (Complex.re_le_norm _).trans (smoothed_bound hk ht _ _)

end Gaussian
end Melting.Upper

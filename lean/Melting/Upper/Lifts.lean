import Melting.Upper.Expansion

/-! Integrate over the uncovered lifts first. For integrability alone a
bound depending on n is harmless and follows directly from the point mass. -/
noncomputable section
open Orientation MeasureTheory Real Finset
namespace Melting.Upper

variable {κ K t : ℝ} (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ)

lemma error_fixed (b : T) (x : V) :
    ‖globalError hk hu n b (liftR x)‖ ≤ n / ampMin K + 1 := by
  let g := inverseMean hk ((n:ℝ)⁻¹ • x)
  have ha : average n (liftR x) = liftR ((n:ℝ)⁻¹ • x) := by
    ext <;> simp [average,liftR,Complex.real_smul]
  let L := fun w => (ell κ (realPart w):ℂ)
  have hl (y : V) : L (liftR y) = (ell κ y:ℂ) := by simp [L,realPart,liftR]
  have hp := (ampMin_pos _).trans_le (amp_lower hk hu g)
  have ht := norm_tilted_W hk hl (liftR g) n b
  have he : proj (liftR g) = liftR g := by simp [proj,realPart,liftR]
  rw [he,tilted,hl] at ht
  simp only [globalError,ha,globalChart_real]
  apply (norm_sub_le _ _).trans
  rw [norm_one, mul_assoc, norm_div,norm_mul,Complex.norm_natCast]
  apply add_le_add_left
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  push_cast at ht
  apply le_trans _ (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (ampMin_pos _) (amp_lower hk hu g))
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) ht) hp.le

lemma kernel_count (ht : 0 < t) (w : CV) :
    Integrable (kernel t w) Measure.count ∧
      (∫ i, kernel t w i ∂Measure.count) = 1+deltaEdge t w := by
  have hs := (heat_sum ht w).div_const (peak t:ℂ)
  have hi : Integrable (kernel t w) Measure.count := integrable_count_iff.mpr hs.summable.norm
  refine ⟨hi,?_⟩
  rw [integral_countable hi,deltaEdge,add_sub_cancel]
  simp only [kernel,Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul]
  exact hs.tsum_eq

def allKernels (t : ℝ) (w : Edge → CV) (S : Finset Edge) (i : ↥S → T) :=
  ∏ e ∈ S, kernel t (w e) (extend S i e)

lemma kernels_count (ht : 0 < t) (w : Edge → CV) (S : Finset Edge) :
    Integrable (allKernels t w S) Measure.count ∧
      (∫ i, allKernels t w S i ∂Measure.count) = ∏ e ∈ S, (1+deltaEdge t (w e)) := by
  have hc : (Measure.count : Measure (↥S → T)) =
      Measure.pi (fun _ : ↥S => (Measure.count : Measure T)) := by
    apply Measure.ext_of_singleton
    intro i
    simp [Measure.pi_singleton]
  have he : allKernels t w S = fun i => ∏ e : ↥S, kernel t (w e) (i e) := by
    funext i
    rw [allKernels,prod_subtype S (fun _ => Iff.rfl)]
    exact prod_congr rfl fun e _ => by simp [extend,e.prop]
  rw [hc,he]
  refine ⟨Integrable.fintype_prod (f := fun e : ↥S => kernel t (w e)) (fun _ =>
    (kernel_count ht _).1),?_⟩
  rw [integral_fintype_prod_eq_prod (fun e : ↥S => kernel t (w e)),
    prod_subtype S (fun _ => Iff.rfl)]
  exact prod_congr rfl fun _ _ => (kernel_count ht _).2

variable {Λ : Region} (X : Edge → V) (z : Disp Λ)

lemma lift_integrable (ht : 0 < t) (L : Finset Face) (S : Finset Edge) :
    Integrable (fun i : ↥S → T =>
      liftProduct hk hu n t (liftArray X) z L S (extend S i)) Measure.count := by
  have hi := (kernels_count ht (noise z (liftArray X)) S).1
  refine (hi.norm.mul_const ((n/ampMin K + 1)^L.card)).mono'
    (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall fun i => ?_)
  rw [liftProduct,norm_mul,norm_prod L]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← prod_const]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro f _
  rw [real_curl]
  exact error_fixed hk hu n _ _

lemma lifts_outside (ht : 0 < t) {L : Finset Face} (hl : L ⊆ faces Λ)
    (T' : Finset Edge) (he : T' ⊆ edges Λ) (hd : Disjoint (cover Λ L) T') :
    integrateLifts hk hu n t (liftArray X) z L (cover Λ L ∪ T') =
      integrateLifts hk hu n t (liftArray X) z L (cover Λ L) *
        ∏ e ∈ T', (1+deltaEdge t (noise z (liftArray X) e)) := by
  rw [← (kernels_count ht _ T').2]
  unfold integrateLifts
  rw [← lift_split hd
    (fun i => liftProduct hk hu n t _ z L (cover Λ L) (extend _ i))
    (allKernels t (noise z (liftArray X)) T')]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun i => ?_
  dsimp only
  rw [← product_agree hk hu n t _ z hl subset_union_left
    (union_subset (cover_subset _ _) he) i, liftProduct,liftProduct,prod_union hd]
  have hh : allKernels t (noise z (liftArray X)) T' (cut subset_union_right i) =
      ∏ e ∈ T', kernel t (noise z (liftArray X) e) (extend (cover Λ L ∪ T') i e) := by
    apply prod_congr rfl
    intro e hj
    simp [extend,cut,hj]
  rw [hh,mul_right_comm]

end Melting.Upper

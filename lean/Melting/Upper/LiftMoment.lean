import Melting.Upper.Period
import Mathlib.MeasureTheory.Integral.Pi

/-! A fourth moment envelope for every covered bond and every real center. -/
noncomputable section
open Orientation MeasureTheory Real
namespace Melting.Upper

def kernel (t : ℝ) (w : CV) (i : T) := liftHeat t w i / (peak t:ℂ)
def edgeMajorant (t : ℝ) (w : CV) (i : T) :=
  ‖kernel t w i‖ * (1+‖vec i + realPart w‖)^4
def edgeConst (t : ℝ) := max 1 (massBound (momentLoss t 2) / peak t)

lemma edgeConst_one (t : ℝ) : 1 ≤ edgeConst t := le_max_left _ _

lemma edge_shift (t : ℝ) (w : CV) (i j : T) :
    edgeMajorant t (liftR (vec j)+w) i = edgeMajorant t w (i+j) := by
  simp [edgeMajorant,kernel,liftHeat,add_assoc]

lemma edge_nonneg (t : ℝ) (w : CV) (i : T) : 0 ≤ edgeMajorant t w i := by
  unfold edgeMajorant; positivity

lemma edge_compact {t : ℝ} (ht : 0 < t) {w : CV} (hw : ‖w‖ ≤ 2) :
    ∃ A ≤ edgeConst t, HasSum (edgeMajorant t w) A := by
  have hp := peak_pos ht
  have h (i : T) : edgeMajorant t w i ≤ exp (momentLoss t 2 - taxicab i) / peak t := by
    rw [edgeMajorant,kernel,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (heat_moment ht hw i) hp.le
  have hs := (massBound_sum (momentLoss t 2)).div_const (peak t)
  have hh := (Summable.of_nonneg_of_le (edge_nonneg _ _) h hs.summable).hasSum
  exact ⟨_,(hasSum_le h hh hs).trans (le_max_right _ _),hh⟩

lemma edge_sum {t : ℝ} (ht : 0 < t) {w : CV} (hw : ‖imaginary w‖ ≤ 1) :
    ∃ A ≤ edgeConst t, HasSum (edgeMajorant t w) A := by
  obtain ⟨j,hj⟩ := reduce_cell (realPart w)
  let x := w-liftR (vec j)
  have hx : ‖x‖ ≤ 2 := by
    rw [show x = w-proj w+liftR (realPart w-vec j) by simp [x,proj]]
    apply (norm_add_le _ _).trans
    rw [proj_norm,norm_liftR]
    linarith
  obtain ⟨A,ha,hs⟩ := edge_compact ht hx
  refine ⟨A,ha,?_⟩
  refine ((Equiv.addRight j).hasSum_iff.mpr hs).congr_fun fun i => ?_
  change _ = edgeMajorant t x (i+j)
  rw [← edge_shift]
  simp [x]

lemma product_majorant {E : Type} [Fintype E] {t : ℝ} (ht : 0 < t)
    (w : E → CV) (hw : ∀ e, ‖imaginary (w e)‖ ≤ 1) :
    let F := fun i : E → T => ∏ e, edgeMajorant t (w e) (i e)
    Integrable F Measure.count ∧ (∫ i, F i ∂Measure.count) ≤ edgeConst t ^ Fintype.card E := by
  intro F
  have hc : (Measure.count : Measure (E → T)) =
      Measure.pi (fun _ : E => (Measure.count : Measure T)) := by
    apply Measure.ext_of_singleton
    intro i
    simp [Measure.pi_singleton]
  have he (e : E) :
      Integrable (edgeMajorant t (w e)) Measure.count ∧
      (∫ i, edgeMajorant t (w e) i ∂Measure.count) ≤ edgeConst t := by
    obtain ⟨A,ha,hs⟩ := edge_sum ht (hw e)
    have hi : Integrable (edgeMajorant t (w e)) Measure.count := by
      rw [integrable_count_iff]
      simpa only [Real.norm_eq_abs,abs_of_nonneg (edge_nonneg _ _ _)] using hs.summable
    refine ⟨hi,?_⟩
    rw [integral_countable hi]
    simpa only [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul,hs.tsum_eq] using ha
  rw [hc]
  refine ⟨Integrable.fintype_prod (f := fun e => edgeMajorant t (w e)) (fun e => (he e).1),?_⟩
  unfold F
  rw [integral_fintype_prod_eq_prod (fun e => edgeMajorant t (w e))]
  apply le_trans (Finset.prod_le_prod₀
    (fun e _ => integral_nonneg (edge_nonneg _ _)) (fun e _ => (he e).2))
  simp

end Melting.Upper

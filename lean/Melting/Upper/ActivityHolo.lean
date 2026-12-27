import Melting.Upper.LocalActivity

/-! Holomorphy in independent bond variables, tested on complex curves.
The majorant may depend on the real center for local analyticity. The
numerical bound in LocalActivity is uniform over that center. -/
noncomputable section
open Orientation Real MeasureTheory Finset
namespace Melting.Upper

variable {E F D : Type} [Fintype E] [Fintype F] [Fintype D]
  {κ K t C R : ℝ} {n : ℕ} {s : Set ℂ}

lemma compact_majorant {t : ℝ} (ht : 0 < t) {w : CV} (hw : ‖w‖ ≤ R) (i : T) :
    edgeMajorant t w i ≤ exp (momentLoss t R - taxicab i) / peak t := by
  rw [edgeMajorant,kernel,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (peak_pos ht),
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (heat_moment ht hw i) (peak_pos ht).le

lemma int_envelope (E : Type) [Fintype E] (t R : ℝ) :
    Integrable (fun i : E → T => ∏ e, exp (momentLoss t R - taxicab (i e)) / peak t)
      Measure.count := by
  have hc : (Measure.count : Measure (E → T)) =
      Measure.pi (fun _ : E => (Measure.count : Measure T)) := by
    apply Measure.ext_of_singleton
    intro i
    simp [Measure.pi_singleton]
  rw [hc]
  apply Integrable.fintype_prod (f := fun (_ : E) i => exp (momentLoss t R - taxicab i)/peak t)
  intro i
  apply Integrable.div_const
  rw [integrable_count_iff]
  simpa only [Real.norm_eq_abs,abs_of_pos (exp_pos _)] using (massBound_sum (momentLoss t R)).summable

theorem Parameters.local_holo (H : Parameters K t C n) (hk : 1 ≤ κ) (hu : κ ≤ K)
    (A : Marks E F) (hs : IsOpen s)
    (w : ℂ → E → CV) (b : (E → T) → F → T) (q : ℂ → F → CV) (v : ℂ → D → CV)
    (hw : DifferentiableOn ℂ w s) (hq : DifferentiableOn ℂ q s) (hv : DifferentiableOn ℂ v s)
    (hc : ∀ z ∈ s, A.Compatible (w z) b (q z))
    (hi : ∀ z ∈ s, ∀ f, ‖imaginary (q z f)‖ ≤ 3)
    (hr : ∀ z ∈ s, ∀ e, ‖w z e‖ ≤ R)
    (hr' : ∀ z ∈ s, ∀ j, ‖v z j‖ ≤ R) :
    DifferentiableOn ℂ (fun z => localWeight hk hu n t (w z) b (q z) (v z)) s := by
  have hq' (f : F) (j : T) : DifferentiableOn ℂ
      (fun z => globalError hk hu n j (q z f)) s := by
    apply global_error_holo hk hu hs (differentiableOn_pi.mp hq f)
    intro z hz
    have ht := div_le_div_of_nonneg_right (hi z hz f) (Nat.cast_nonneg (α := ℝ) n)
    apply ht.trans_lt
    have h2 := H.width_ok
    unfold width at h2
    rw [div_eq_mul_inv (2:ℝ)] at h2
    rw [div_eq_mul_inv (3:ℝ)]
    linarith [chart_pos K]
  let G := fun z i => covered hk hu n t (w z) b (q z) i
  have hd (i : E → T) : DifferentiableOn ℂ (fun z => G z i) s := by
    unfold G covered
    apply DifferentiableOn.mul
    · apply DifferentiableOn.fun_finsetProd
      intro e _
      have h := differentiableOn_pi.mp hw e
      unfold kernel liftHeat bell gram bil
      fun_prop
    · apply DifferentiableOn.fun_finsetProd
      exact fun f _ => hq' f (b i f)
  have hb (z : ℂ) (hz : z ∈ s) (i : E → T) : ‖G z i‖ ≤
      (10*C/n)^Fintype.card F * ∏ e, exp (momentLoss t R - taxicab (i e))/peak t := by
    have ha := H.hc
    apply (covered_majorant hk hu H.hc (H.local_limit κ hk hu) t A.c A.row A.col
      (w z) b (q z) (hi z hz) i ((hc z hz).real i)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact prod_le_prod₀ (fun _ _ => edge_nonneg _ _ _) (fun e _ => compact_majorant H.ht (hr z hz e) _)
  have hcov := integral_holo (F := G) hs
    (fun _ => (measurable_of_countable _).aestronglyMeasurable) hd
    ((int_envelope E t R).const_mul ((10*C/n)^Fintype.card F)) hb
  unfold localWeight
  apply DifferentiableOn.mul hcov
  apply DifferentiableOn.fun_finsetProd
  intro j _
  exact ((theta_holo H.ht hs (differentiableOn_pi.mp hv j)
    (fun z hz => hr' z hz j)).div_const _).sub (differentiableOn_const _)

end Melting.Upper

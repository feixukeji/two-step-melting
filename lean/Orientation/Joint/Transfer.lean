import Orientation.Joint.Window

/-! Positivity on the sample fundamental domain. Works also for disconnected
regions, and uses no parametrization of the hole winding numbers. -/
noncomputable section
open MeasureTheory Filter Real
open scoped Topology
namespace Orientation.Joint
variable {Λ : Region} {f : Sample Λ → ℝ}
private instance ref_fin (Λ : Region) : SFinite (reference Λ) := by
  unfold reference; infer_instance

private lemma add_meas (Λ : Region) : Measurable (fun z : Sample Λ × Sample Λ => z.1+z.2) := by
  exact (measurable_fst.fst.add measurable_snd.fst).prodMk
    (measurable_fst.snd.add measurable_snd.snd)


private lemma overlap_measurable (Λ : Region) (t : ℝ) : Measurable (overlap (Λ := Λ) t) := by
  have h : Measurable (fun z : Sample Λ × Sample Λ => window t z.2 * window t (z.1+z.2)) :=
    ((window_measurable Λ t).comp measurable_snd).mul
      ((window_measurable Λ t).comp (add_meas Λ))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := reference Λ)).measurable.div_const _

private lemma window_times {X : Type} [MeasurableSpace X] {ν : Measure X} {F : X → ℝ}
    {a : X → Sample Λ} {t : ℝ} (ht : 0 < t) (ha : Measurable a) (hi : Integrable F ν) :
    Integrable (fun x => window t (a x) * F x) ν := by
  refine hi.norm.mono' (((window_measurable Λ t).comp ha).aestronglyMeasurable.mul
    hi.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  change ‖window t (a x) * F x‖ ≤ ‖F x‖
  rw [norm_mul,Real.norm_eq_abs (window _ _),abs_of_pos (show 0 < window t (a x) from exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (window_le ht _)

lemma positive_overlap (hi : Integrable f (reference Λ))
    (hg : ∀ m p, f (gauge Λ m+p) = f p) (he : ∀ p, f (-p) = f p)
    (hs : ∀ n : ℕ, ∀ x : Fin n → Sample Λ, 0 ≤ ∑ i, ∑ j, f (x i - x j))
    {t : ℝ} (ht : 0 < t) : 0 ≤ ∫ p, overlap t p * f p ∂reference Λ := by
  let μ := reference Λ
  have : SFinite μ := ref_fin Λ
  have hw := window_integrable Λ ht
  have hsub (x : Sample Λ) : Integrable (fun y => window t y * f (y-x)) μ := by
    have h := shift_integrable f hg (-x) hi
    simpa only [id_eq,sub_eq_neg_add] using window_times ht measurable_id h
  have hswap (x : Sample Λ) :
      window t x * (∫ y, window t y * f (y-x) ∂μ) =
        ∫ y, window t (y+x) * (window t x * f y) ∂μ := by
    have hh : ∀ m y, window t (gauge Λ m+y) * f (gauge Λ m+y-x) =
        window t y * f (y-x) := by
      intro m y
      rw [window_gauge,add_sub_assoc,hg]
    rw [← shift_integral (fun y => window t y * f (y-x)) hh x,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      dsimp only
      rw [add_sub_cancel_left,add_comm x y,mul_left_comm])
  have hprod : Integrable (fun z : Sample Λ × Sample Λ =>
      window t (z.2+z.1) * (window t z.1 * f z.2)) (μ.prod μ) :=
    window_times ht ((add_meas Λ).comp measurable_swap) (hw.mul_prod hi)
  have houter : Integrable (fun x => window t x * ∫ y, window t y * f (y-x) ∂μ) μ := by
    simp_rw [hswap]
    exact hprod.integral_prod_left
  have ha := average (fun x y => f (y-x)) (window t)
    (fun _ => exp_nonneg _) hw (window_pos Λ ht) (fun x y => by rw [← he (y-x),neg_sub])
    (f 0) (by simp) (fun n x => by rw [Finset.sum_comm]; exact hs n x) hsub houter
  change 0 ≤ ∫ x, window t x * (∫ y, window t y * f (y-x) ∂μ) ∂μ at ha
  simp_rw [hswap] at ha
  rw [integral_integral_swap hprod] at ha
  have hh (x y : Sample Λ) : window t (y+x) * (window t x * f y) =
      window t x * window t (y+x) * f y := by ring
  simp_rw [hh,integral_mul_const] at ha
  unfold overlap
  simp_rw [div_mul_eq_mul_div,integral_div]
  exact div_nonneg ha (window_pos Λ (by positivity)).le

theorem positive_integral (hm : Measurable f) (hi : Integrable f (reference Λ))
    (hg : ∀ m p, f (gauge Λ m+p) = f p) (he : ∀ p, f (-p) = f p)
    (hs : ∀ n : ℕ, ∀ x : Fin n → Sample Λ, 0 ≤ ∑ i, ∑ j, f (x i - x j)) :
    0 ≤ ∫ p, f p ∂reference Λ := by
  have ht : Tendsto (fun t : ℝ => ∫ p, overlap t p * f p ∂reference Λ)
      (𝓝[>] 0) (𝓝 (∫ p, f p ∂reference Λ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun p => ‖f p‖)
    · exact Eventually.of_forall fun t => ((overlap_measurable Λ t).mul hm).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Eventually.of_forall fun x => by
        have h := overlap_bounds (show 0 < t from ht) x
        rw [norm_mul,Real.norm_eq_abs (overlap _ _),abs_of_nonneg ((exp_nonneg _).trans h.1)]
        exact mul_le_of_le_one_left (norm_nonneg _) h.2
    · exact hi.norm
    · apply Eventually.of_forall
      intro p
      have hh : Tendsto (fun t => window t p) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun t => window t p) := by unfold window; fun_prop
        simpa [window] using (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
      have hl : Tendsto (fun t => overlap t p) (𝓝[>] 0) (𝓝 1) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds
          (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (overlap_bounds ht p).1)
          (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (overlap_bounds ht p).2)
      simpa using hl.mul_const (f p)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact positive_overlap hi hg he hs ht

end Orientation.Joint

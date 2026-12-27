import Melting.Infinite.Basic

noncomputable section
open Orientation MeasureTheory Filter Real Topology
namespace Melting.Infinite

variable {Λ : Region} {w E β M : ℝ} {F : Config → ℝ}

private lemma diff_sq (x y : ℝ) : (x-y)^2 ≤ 2*x^2 + 2*y^2 := by
  linarith [sq_nonneg (x+y)]

private lemma diff_sum {I : Type} (S : Finset I) (x y : I → ℝ) :
    ∑ i ∈ S, (x i-y i)^2 ≤ 2*(∑ i ∈ S, x i ^ 2) + 2*(∑ i ∈ S, y i ^ 2) := by
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum] using
    Finset.sum_le_sum (s := S) (fun i _ => diff_sq (x i) (y i))

lemma energy_sub (Λ : Region) (hw : 0 < w) (hE : 0 < E) (z y : Config) :
    energy Λ w E (z-y) ≤ 2*energy Λ w E z + 2*energy Λ w E y := by
  have hb (e) : B (z.1-y.1) e = B z.1 e - B y.1 e := by
    ext <;> simp [B,d,u,cart] <;> ring
  have hp (e) : P (B (z-y).1) e = P (B z.1) e - P (B y.1) e := by
    simp [P,dot,hb]; ring
  let s := fun z : Config => fun e => (z.2 e : ℝ)
  let L := fun z : Config => localQ (B z.1) (s z)
  have hc (f) : curl (s (z-y)) f = curl (s z) f - curl (s y) f := by
    unfold curl; split <;> simp [s] <;> ring
  have hq (f) : L (z-y) f = L z f - L y f := by
    simp only [L,localQ_center,curl]
    split <;> ext <;> simp [s,hb] <;> ring
  have hq' : (∑ f ∈ faces Λ, Orientation.sq (L (z-y) f)) ≤
      2*(∑ f ∈ faces Λ, Orientation.sq (L z f)) + 2*(∑ f ∈ faces Λ, Orientation.sq (L y f)) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun f _ => ?_
    rw [hq]
    simp only [Orientation.sq,dot,Prod.fst_sub,Prod.snd_sub]
    linarith only [diff_sq (L z f).1 (L y f).1,diff_sq (L z f).2 (L y f).2]
  let D := fun z : Config => (∑ e ∈ edges Λ, P (B z.1) e ^ 2) / 2 +
    w * (∑ f ∈ faces Λ, Orientation.sq (L z f)) + E * ∑ f ∈ faces Λ, curl (s z) f ^ 2
  change D (z-y) ≤ 2*D z + 2*D y
  simp only [D,hp,hc]
  linarith only [diff_sum (edges Λ) (P (B z.1)) (P (B y.1)),
    mul_le_mul_of_nonneg_left hq' hw.le,
    mul_le_mul_of_nonneg_left (diff_sum (faces Λ) (curl (s z)) (curl (s y))) hE.le]

lemma envelope (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) (z : Config) (t : Draw Λ) :
    ρ Λ w E β z t ≤ ρ Λ w E (β/2) 0 t * exp (β * energy Λ w E (draw Λ z 0)) := by
  have hd : draw Λ z t - draw Λ z 0 = draw Λ 0 t := by
    ext <;> simp [draw,fill] <;> split <;> simp_all
  have h := energy_sub Λ hw hE (draw Λ z t) (draw Λ z 0)
  rw [hd] at h
  unfold ρ weight; rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h hb.le]

variable (hΛ : IsBox Λ) (hw : 0 < w) (hE : 0 < E) (hb : 0 < β)
include hΛ hw hE hb

lemma int_ρ (z : Config) : Integrable (ρ Λ w E β z) (ref Λ) := by
  refine ((integrable_ρ hΛ hw hE (half_pos hb)).mul_const
    (exp (β * energy Λ w E (draw Λ z 0)))).mono'
    (measurable_ρ _ _ _ _ _).aestronglyMeasurable (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ ρ Λ w E β z t from (exp_pos _).le)]
  exact envelope hw hE hb _ _

lemma mass_pos (z : Config) : 0 < massAt Λ w E β z := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le)
    (int_ρ hΛ hw hE hb z)).mpr
  apply lt_of_lt_of_le (b := ref Λ ({0} ×ˢ Set.univ))
  · simp [ref,Measure.prod_prod,volume_cell]
  exact measure_mono fun t _ => (exp_pos _).ne'

def K (Λ : Region) (w E β : ℝ) (z : Config) (F : Config → ℝ) :=
  (∫ t, ρ Λ w E β z t * F (draw Λ z t) ∂ref Λ) / massAt Λ w E β z

lemma int_num (hf : Measurable F) (hM : ∀ z, |F z| ≤ M) (z : Config) :
    Integrable (fun t => ρ Λ w E β z t * F (draw Λ z t)) (ref Λ) := by
  refine ((int_ρ hΛ hw hE hb z).mul_const M).mono'
    ((measurable_ρ _ _ _ _ _).mul (hf.comp ((cont_draw Λ).comp
      (continuous_const.prodMk continuous_id)).measurable)).aestronglyMeasurable ?_
  filter_upwards with t
  have ht : 0 ≤ ρ Λ w E β z t := (exp_pos _).le
  rw [norm_mul,Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (hM _) ht

omit hΛ hw hE hb in
lemma meas_mass (Λ : Region) (w E β : ℝ) : Measurable (massAt Λ w E β) :=
  (StronglyMeasurable.integral_prod_right' (ν := ref Λ)
    (cont_ρ Λ w E β).stronglyMeasurable).measurable

omit hΛ hw hE hb in
lemma meas_K (Λ : Region) (w E β : ℝ) (hf : Measurable F) :
    Measurable fun z => K Λ w E β z F :=
  (StronglyMeasurable.integral_prod_right' (ν := ref Λ)
    (((cont_ρ Λ w E β).measurable.mul
    (hf.comp (cont_draw Λ).measurable)).stronglyMeasurable)).measurable.div (meas_mass Λ w E β)

lemma bound_K (hf : Measurable F) (hM : ∀ z, |F z| ≤ M) (z : Config) :
    |K Λ w E β z F| ≤ M := by
  have hp := mass_pos hΛ hw hE hb z
  rw [K,abs_div,abs_of_pos hp,div_le_iff₀ hp,massAt,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (int_num hΛ hw hE hb hf hM z).norm
      ((int_ρ hΛ hw hE hb z).const_mul M) ?_)
  intro t
  have ht : 0 ≤ ρ Λ w E β z t := (exp_pos _).le
  dsimp only
  rw [norm_mul,Real.norm_of_nonneg ht,mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM _) ht

lemma int_K (hf : Measurable F) (hM : ∀ z, |F z| ≤ M) (μ : Measure Config) [IsFiniteMeasure μ] :
    Integrable (fun z => K Λ w E β z F) μ :=
  .of_bound (meas_K Λ w E β hf).aestronglyMeasurable M
    (.of_forall (bound_K hΛ hw hE hb hf hM))

lemma cont_num (hf : Continuous F) (hM : ∀ z, |F z| ≤ M) :
    Continuous fun z => ∫ t, ρ Λ w E β z t * F (draw Λ z t) ∂ref Λ := by
  apply continuous_iff_seqContinuous.mpr
  intro a z ha
  have hc : Continuous fun y : Config => exp (β * energy Λ w E (draw Λ y 0)) :=
    (continuous_const.mul ((cont_E Λ w E).comp
      ((cont_draw Λ).comp (continuous_id.prodMk continuous_const)))).rexp
  obtain ⟨C,hC⟩ := ha.isCompact_insert_range.exists_bound_of_continuousOn hc.continuousOn
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (int_num hΛ hw hE hb hf.measurable hM (a n)).aestronglyMeasurable)
    (((integrable_ρ hΛ hw hE (half_pos hb)).mul_const C).mul_const M) ?_ ?_
  · intro n
    filter_upwards with t
    have ht : 0 ≤ ρ Λ w E β (a n) t := (exp_pos _).le
    rw [norm_mul,Real.norm_of_nonneg ht]
    apply (mul_le_mul_of_nonneg_left (hM _) ht).trans
    exact mul_le_mul_of_nonneg_right ((envelope hw hE hb _ _).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC _ (.inr ⟨n,rfl⟩)))
        (exp_pos _).le)) ((abs_nonneg _).trans (hM z))
  · filter_upwards with t
    have ht : Tendsto (fun n => (a n,t)) atTop (𝓝 (z,t)) := ha.prodMk_nhds tendsto_const_nhds
    exact ((cont_ρ Λ w E β).continuousAt.tendsto.comp ht).mul
      (hf.continuousAt.tendsto.comp ((cont_draw Λ).continuousAt.tendsto.comp ht))

lemma cont_K (hf : Continuous F) (hM : ∀ z, |F z| ≤ M) :
    Continuous fun z => K Λ w E β z F := by
  have hm : Continuous (massAt Λ w E β) := by
    unfold massAt; simpa using cont_num hΛ hw hE hb (F := fun _ => 1) continuous_const (M := 1) (by simp)
  exact (cont_num hΛ hw hE hb hf hM).div hm fun z => (mass_pos hΛ hw hE hb z).ne'

end Melting.Infinite

import Melting.Upper.Precision

/-! Gaussian smoothing directly in Z = D⁻¹Y. This eliminates any
Jacobian in the conditional law. D = I - op/14 and γ = 1/(14t). -/
noncomputable section
open Orientation Real Finset MeasureTheory
namespace Melting.Upper.Gaussian

variable {Λ : Region}

def gamma (t : ℝ) := 1/(14*t)
def D (Z : BondArray Λ) := Z - (1/14:ℝ) • op Z

def prior (t : ℝ) (Z : BondArray Λ) :=
  gamma t / 2 * (cost Z - inner (op Z) (op Z)/14)
def post (t : ℝ) (Z : BondArray Λ) :=
  (inner Z Z - cost Z / 14)/(2*t)
def penalty (t : ℝ) (T Y : BondArray Λ) := inner (T-Y) (T-Y)/(2*t)

theorem complete {t : ℝ} (ht : 0 < t) (T Z : BondArray Λ) :
    prior t Z + penalty t T (D Z) = gamma t / 2 * cost T + post t (Z-T) := by
  unfold prior penalty D post gamma
  simp only [inner_sub,inner_sub_right,inner_smul,inner_smul_right,cost_sub,
    symmetry T Z,symmetry T (op Z),symmetry Z (op Z),op_self]
  field_simp
  ring

lemma post_lower {t : ℝ} (ht : 0 < t) (X : BondArray Λ) :
    inner X X / (4*t) ≤ post t X := by
  rw [post,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (cost_le X) ht.le]

lemma prior_lower {t : ℝ} (ht : 0 < t) (X : BondArray Λ) :
    gamma t/4 * cost X ≤ prior t X := by
  have hg : 0 < gamma t := by unfold gamma; positivity
  unfold prior
  linarith only [mul_le_mul_of_nonneg_left (op_bound X) hg.le]

lemma cart_metric (x : V) : Orientation.sq (cart x) = metricSq x := by
  simp [Orientation.sq,cart,dot,metricSq]
  linear_combination (x.2^2/4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

lemma inner_eval (X : BondArray Λ) : inner X X = ∑ i, metricSq (X i) := by
  rw [inner,sum_subtype (edges Λ) (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro e _
  change Orientation.sq _ = _
  simp [embed,e.prop,cart_metric]

lemma inner_lower (X : BondArray Λ) : ∑ i, ‖X i‖^2 ≤ 2*inner X X := by
  rw [inner_eval,mul_sum]
  apply sum_le_sum
  intro i _
  have hh : ‖X i‖^2 ≤ (X i).1^2+(X i).2^2 := by
    rw [Prod.norm_def]
    rcases le_total ‖(X i).1‖ ‖(X i).2‖ with h|h
    · rw [max_eq_right h,Real.norm_eq_abs,sq_abs]
      linarith [sq_nonneg (X i).1]
    · rw [max_eq_left h,Real.norm_eq_abs,sq_abs]
      linarith [sq_nonneg (X i).2]
  unfold metricSq
  linarith only [hh,sq_nonneg ((X i).1+(X i).2)]

lemma continuous_inner : Continuous (fun X : BondArray Λ => inner X X) := by
  simp_rw [inner_eval]
  unfold metricSq
  fun_prop

lemma continuous_cost : Continuous (cost (Λ := Λ)) := continuous_quad Λ

lemma continuous_op : Continuous (op (Λ := Λ)) := by
  have he (e : Edge) : Continuous (fun X : BondArray Λ => embed X e) := by
    unfold embed; split
    · unfold cart; fun_prop
    · exact continuous_const
  have hc (f : Face) : Continuous (fun X : BondArray Λ => curl (embed X) f) := by
    unfold curl; split <;> fun_prop
  apply continuous_pi
  intro e
  have hd : Continuous (fun X : BondArray Λ => dual (curl (embed X)) e) := by
    unfold dual; split_ifs <;> fun_prop
  have hp : Continuous (fun X : BondArray Λ => P (embed X) e) := by
    unfold P dot; fun_prop
  have hh := (hp.smul (continuous_const (y := dir e))).add hd
  exact (show Continuous latticeCoords by unfold latticeCoords; fun_prop).comp hh

lemma continuous_D : Continuous (D (Λ := Λ)) := continuous_id.sub ((continuous_const (y := (1/14:ℝ))).smul continuous_op)

lemma continuous_prior (t : ℝ) : Continuous (prior (Λ := Λ) t) :=
  continuous_const.mul (continuous_cost.sub ((continuous_inner.comp continuous_op).div_const _))
lemma continuous_post (t : ℝ) : Continuous (post (Λ := Λ) t) :=
  (continuous_inner.sub (continuous_cost.div_const _)).div_const _

theorem post_integrable (Λ : Region) {t : ℝ} (ht : 0 < t) :
    Integrable (fun X : BondArray Λ => exp (-post t X)) := by
  let c := 1/(8*t)
  have hc : 0 < c := by unfold c; positivity
  have hi : Integrable (fun X : BondArray Λ => ∏ i, gauss c (X i)) :=
    Integrable.fintype_prod (f := fun _ => gauss c) (fun _ => gauss_integrable hc)
  refine hi.mono' (continuous_post _).neg.rexp.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun X => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  unfold gauss
  rw [← exp_sum,← mul_sum,exp_le_exp,neg_mul,neg_le_neg_iff]
  apply le_trans _ (post_lower ht _)
  unfold c
  field_simp
  linarith only [inner_lower X]

def normalization (Λ : Region) (t : ℝ) := ∫ X : BondArray Λ, exp (-post t X)

lemma normalization_pos (Λ : Region) {t : ℝ} (ht : 0 < t) : 0 < normalization Λ t :=
  integral_exp_pos (post_integrable Λ ht)

lemma noise_law {t : ℝ} (ht : 0 < t) (T : BondArray Λ) :
    (∫ Z, exp (-prior t Z) * exp (-penalty t T (D Z))) =
      normalization Λ t * exp (-(gamma t/2)*cost T) := by
  have he (Z : BondArray Λ) : exp (-prior t Z) * exp (-penalty t T (D Z)) =
      exp (-post t (Z-T)) * exp (-(gamma t/2)*cost T) := by
    rw [← exp_add,← exp_add]; congr 1; linarith only [complete ht T Z]
  simp_rw [he,sub_eq_neg_add]
  rw [integral_mul_const,integral_add_left_eq_self (fun X => exp (-post t X)) (-T)]
  rfl

lemma heat_real (t : ℝ) (X : BondArray Λ) :
    heat t (liftArray X) = (exp (-inner X X/(2*t)):ℂ) := by
  rw [heat,heatLog,Complex.ofReal_exp,inner_eval]
  congr 1
  simp only [liftArray,gram_real,cart_metric]
  rw [← Finset.sum_div,← sum_neg_distrib]
  push_cast; rfl

end Melting.Upper.Gaussian

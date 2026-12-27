import Melting.Upper.SmoothCharacter

/-! Analytic shift of the smoothing Gaussian on the unscaled integration
space. All directions here are in lattice coordinates. -/
noncomputable section
open Orientation Real MeasureTheory Finset
namespace Melting.Upper.Gaussian
variable {Λ : Region} {t : ℝ}

lemma inner_add (X Y Z : BondArray Λ) : inner (X+Y) Z = inner X Z + inner Y Z := by
  have h := inner_sub (X+Y) Y Z
  rw [add_sub_cancel_right] at h
  linarith

lemma inner_add_right (X Y Z : BondArray Λ) : inner X (Y+Z) = inner X Y + inner X Z := by
  rw [symmetry,inner_add,symmetry Y,symmetry Z]

lemma inner_separates {X Y : BondArray Λ} (h : ∀ Z, inner X Z = inner Y Z) : X = Y := by
  by_contra hn
  have he : inner (X-Y) (X-Y) = 0 := by rw [inner_sub,h,sub_self]
  have hz : cost (X-Y) = 0 :=
    le_antisymm ((cost_le _).trans_eq (by rw [he,mul_zero])) (quad_nonneg _ _)
  exact hn (sub_eq_zero.mp (quad_zero hz))

def opMap (Λ : Region) : BondArray Λ →ₗ[ℝ] BondArray Λ where
  toFun := op
  map_add' X Y := by
    apply inner_separates
    intro Z
    rw [← adj,inner_add,adj,adj,inner_add]
  map_smul' r X := by
    apply inner_separates
    intro Z
    rw [← adj,inner_smul,adj,RingHom.id_apply,inner_smul]

def damping (Λ : Region) : BondArray Λ →ₗ[ℝ] BondArray Λ :=
  LinearMap.id - (1/14:ℝ) • opMap Λ

lemma D_line (r : ℝ) (U Z : BondArray Λ) : D (r • U + Z) = r • D U + D Z :=
  show damping Λ (r • U + Z) = r • damping Λ U + damping Λ Z by rw [map_add,map_smul]

lemma prior_nonneg (ht : 0 < t) (Z : BondArray Λ) : 0 ≤ prior t Z :=
  (mul_nonneg (by have := gamma_pos ht; positivity : 0 ≤ gamma t/4)
    (show 0 ≤ cost Z from quad_nonneg _ _)).trans (prior_lower ht _)

lemma prior_pos (ht : 0 < t) {Z : BondArray Λ} (hz : Z ≠ 0) : 0 < prior t Z :=
  (mul_pos (by have := gamma_pos ht; positivity : 0 < gamma t/4)
    (show 0 < cost Z from lt_of_le_of_ne (quad_nonneg _ _) (fun h =>
      hz (quad_zero h.symm)))).trans_le (prior_lower ht _)

def linearPart (t : ℝ) (U Z : BondArray Λ) :=
  gamma t * (inner (op U) Z - inner (op U) (op Z)/14)

lemma prior_line (t r : ℝ) (U Z : BondArray Λ) :
    prior t (r • U+Z) = prior t Z + r * linearPart t U Z + r^2 * prior t U := by
  have he : op (r • U + Z) = r • op U + op Z := by
    change opMap Λ (r • U + Z) = _
    rw [map_add,map_smul]; rfl
  simp only [prior,linearPart,← op_self,he,inner_add,inner_add_right,inner_smul,inner_smul_right,
    symmetry (op Z) (op U),← adj U Z,symmetry (op Z) U]
  ring

lemma linear_bound (ht : 0 < t) (U Z : BondArray Λ) :
    linearPart t U Z ^ 2 ≤ 4*prior t Z*prior t U := by
  by_cases hu : U = 0
  · have he : op U = 0 := by change opMap Λ U = _; rw [hu,map_zero]
    have h0 (Y : BondArray Λ) : inner 0 Y = 0 := by simpa using inner_smul Z Y 0
    have hl : linearPart t U Z = 0 := by simp [linearPart,he,h0]
    rw [hl,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (mul_nonneg (by norm_num) (prior_nonneg ht _)) (prior_nonneg ht _)
  have hp := prior_pos ht hu
  have hh := prior_nonneg ht ((-linearPart t U Z/(2*prior t U)) • U+Z)
  rw [prior_line] at hh
  field_simp at hh
  linarith only [hh]

lemma prior_integrable (Λ : Region) (ht : 0 < t) :
    Integrable (fun X : BondArray Λ => exp (-prior t X/2)) := by
  obtain ⟨c,hc,h⟩ := coercive Λ
  let N : ℝ := (edges Λ).card + 1
  let b := gamma t*c/(8*N)
  have hg := gamma_pos ht
  have hN : 0 < N := by unfold N; positivity
  have hb : 0 < b := by unfold b; positivity
  have hi : Integrable (fun X : BondArray Λ => ∏ i, gauss b (X i)) :=
    Integrable.fintype_prod (f := fun _ => gauss b) (fun _ => gauss_integrable hb)
  refine hi.mono' (((continuous_prior _).neg.div_const 2).rexp.measurable.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun X => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  unfold gauss
  rw [← exp_sum,← mul_sum,exp_le_exp,neg_mul,neg_div,neg_le_neg_iff]
  have hl : ∑ i, ‖X i‖^2 ≤ N * ‖X‖^2 := by
    have h' := sum_le_card_nsmul univ (fun i => ‖X i‖^2) (‖X‖^2)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm X i) 2)
    rw [card_univ,Fintype.card_coe,nsmul_eq_mul] at h'
    unfold N; nlinarith
  apply (mul_le_mul_of_nonneg_left hl hb.le).trans
  rw [show b * (N*‖X‖^2) = gamma t/8*(c*‖X‖^2) by unfold b; field_simp]
  have h' : c*‖X‖^2 ≤ cost X := h X
  linarith only [mul_le_mul_of_nonneg_left h' hg.le,prior_lower ht X]

def gaussianLine (t : ℝ) (G : BondArray Λ →ₗ[ℝ] ℝ) (U : BondArray Λ) (z : ℂ) (Z : BondArray Λ) :=
  Complex.exp (-((prior t Z:ℂ)+z*linearPart t U Z + z^2*prior t U) +
    Complex.I*((G Z:ℂ)+z*G U))

lemma gaussianLine_real (t : ℝ) (G : BondArray Λ →ₗ[ℝ] ℝ) (U Z : BondArray Λ) (r : ℝ) :
    gaussianLine t G U r Z = (exp (-prior t (r • U+Z)):ℂ)*phase (G (r • U+Z)) := by
  rw [gaussianLine,phase,prior_line,map_add,map_smul,smul_eq_mul,Complex.ofReal_exp,← Complex.exp_add]
  congr 1; push_cast; ring

lemma gaussianLine_meas (t : ℝ) (G : BondArray Λ →ₗ[ℝ] ℝ) (U : BondArray Λ) (z : ℂ) :
    Measurable (gaussianLine t G U z) := by
  have hc : Continuous (linearPart t U) := by
    have h (X : BondArray Λ) : Continuous (fun Z => inner X Z) := by
      unfold inner
      apply continuous_finsetSum
      intro e he
      simp only [dot,embed,he,↓reduceDIte,cart]
      fun_prop
    exact continuous_const.mul ((h _).sub (((h _).comp continuous_op).div_const _))
  have hq := continuous_prior (Λ := Λ) t
  have hG := G.continuous_of_finiteDimensional
  apply Continuous.measurable
  unfold gaussianLine
  fun_prop

end Melting.Upper.Gaussian

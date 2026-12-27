import Melting.Upper.BlockForm

/-! The free site and charge measure for a triangular block. -/
noncomputable section
open Orientation Real MeasureTheory Finset
namespace Melting.Upper.Block
set_option maxHeartbeats 600000
variable {Λ : Region} {n : ℕ} {K γ β : ℝ}

def H (K γ : ℝ) (p : Points Λ n) := raised Λ n K γ (coordinates Λ n p)
def H₀ (K β : ℝ) (p : Sample Λ) := original Λ K β (bondsAt Λ p)

lemma original_weight (hk : 0 < K) (hb : 0 < β) (p : Sample Λ) :
    Melting.gauss (H₀ K β) p = density Λ (quadratic (K/β)) β 0 0 0 p := by
  rw [density_zero (div_pos hk hb) hb,elastic_norm Λ (div_pos hk hb) hb,
    mul_div_cancel₀ _ hb.ne',Melting.gauss,H₀,original_eval,elastic_eval,curl_eval,extendB_bonds]

lemma base_weight (hg : 0 < γ) (p : Sample Λ) :
    exp (-(γ/2)*Gaussian.cost (Gaussian.field p)) =
      density Λ (quadratic (1/2)) γ 0 0 0 p := by
  rw [density_zero (by norm_num) hg,elastic_norm Λ (by norm_num) hg,
    Gaussian.cost,Gaussian.field_eq,quad]
  ring_nf

lemma raised_nonneg (hk : 0 < K) (hg : 0 < γ) (x : Data Λ n) :
    0 ≤ raised Λ n K γ x := by
  rw [raised_eval,charge_eval]
  exact add_nonneg (mul_nonneg (by positivity) (quad_nonneg _ _))
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg' _))

lemma bonds_readable (Λ : Region) : Readable (gauge Λ).range (bondsAt Λ) := by
  refine ⟨fun m hm => congrArg Prod.fst ((encoding₀ Λ).vanishes m hm),?_⟩
  intro l
  exact (encoding₀ Λ).meas (l.comp (LinearMap.fst ℝ _ _))

lemma original_law (Λ : Region) (hk : 0 < K) (hb : 0 < β) :
    QuadraticLaw (reference Λ) (gauge Λ).range (H₀ K β) := by
  obtain ⟨L,hL,he⟩ := as_squares _ (bonds_readable Λ) (original Λ K β) (by
    intro x
    rw [original_eval,elastic_eval,curl_eval]
    exact add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))
      (mul_nonneg hk.le (sum_nonneg fun _ _ => sq_nonneg' _)))
  have hi : Integrable (Melting.gauss (H₀ K β)) (reference Λ) := by
    simp_rw [show Melting.gauss (H₀ K β) = density Λ (quadratic (K/β)) β 0 0 0 from
      funext (original_weight hk hb)]
    exact integrable_density Λ 0 0 0 (admissible_quadratic (div_pos hk hb)) hb
  have h : H₀ (Λ := Λ) K β = fun x => 1*squares univ L x := by
    funext p; rw [one_mul]; exact he p
  rw [h] at hi ⊢
  exact hL.law univ _ hi

lemma extra_integrable (Λ : Region) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : Extra Λ n => ∏ f, ∏ i, weight a 0 (z f i)) Measure.count := by
  apply independent (I := ↥(faces Λ)) (A := Fin n → T) (p := fun _ z => ∏ i, weight a 0 (z i))
  intro f
  exact independent (I := Fin n) (A := T) (p := fun _ => weight a 0)
    (fun _ => integrable_count_iff.mpr (summable_weight ha).norm)

lemma raised_law (Λ : Region) (n : ℕ) (hk : 0 < K) (hg : 0 < γ) {a : ℝ} (ha : 0 < a) :
    QuadraticLaw (refD Λ n) (subgroup Λ n) (fun z => a * H K γ z) := by
  obtain ⟨L,hL,he⟩ := as_squares _ (readable Λ n) (raised Λ n K γ) (raised_nonneg hk hg)
  have he' : H (Λ := Λ) (n := n) K γ = squares univ L := funext he
  have hm : Measurable (H (Λ := Λ) (n := n) K γ) := he'.symm ▸ hL.measurable _
  have hi : Integrable (Melting.gauss (fun z => a*H K γ z)) (refD Λ n) := by
    have hb := mul_pos ha hg
    have hi := integrable_density Λ 0 0 0
      (admissible_quadratic (by norm_num : (0:ℝ) < 1/2)) hb
    have hp : 0 < a*(1+K) := by positivity
    refine (hi.mul_prod (extra_integrable Λ n hp)).mono'
      (measurable_const.mul hm).neg.exp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Melting.gauss,Real.norm_eq_abs,abs_of_pos (exp_pos _),H,raised_sample,← base_weight hb]
    rw [show -(a*(γ/2 * Gaussian.cost (Gaussian.field z.1) +
        (1+K)*∑ f : ↥(faces Λ), faceCost (totalCharge z.1 f) (z.2 f))) =
        -(a*γ/2)*Gaussian.cost (Gaussian.field z.1) +
        -(a*(1+K))*∑ f : ↥(faces Λ), faceCost (totalCharge z.1 f) (z.2 f) by ring,
      exp_add,mul_sum,exp_sum]
    apply mul_le_mul_of_nonneg_left _ (exp_nonneg _)
    apply prod_le_prod₀ (fun _ _ => exp_nonneg _)
    intro f _
    rw [exp_face,fiber]
    exact mul_le_of_le_one_left (prod_nonneg fun _ _ => exp_nonneg _) (weight_small _ hp _)
  rw [he'] at hi ⊢
  exact hL.law univ _ hi

def data (Λ : Region) (n : ℕ) (hk : 0 < K) (hg : 0 < γ) :
    Window.Data (refD Λ n) (subgroup Λ n) :=
  ⟨H K γ,fun _ => raised_nonneg hk hg _,Restrict.product_law _ _,fun _ => raised_law Λ n hk hg⟩

lemma law (Λ : Region) (n : ℕ) (hk : 0 < K) (hg : 0 < γ) :
    QuadraticLaw (refD Λ n) (subgroup Λ n) (H K γ) := by
  simpa only [one_mul] using raised_law Λ n hk hg one_pos

def scale (Λ : Region) (n : ℕ) (K : ℝ) := (normalizer (1+K) 0 ^ (n+1)) ^ (faces Λ).card

lemma scale_pos (Λ : Region) (n : ℕ) (hk : 0 < K) : 0 < scale Λ n K := by
  have h := normalizer_pos (show 1 ≤ 1+K by linarith) 0
  unfold scale; positivity

lemma charge_average (hk : 0 < K) (γ : ℝ) (n : ℕ) (p : Sample Λ) :
    (∫ z : Extra Λ n, Melting.gauss (H K γ) (p,z) ∂Measure.count) =
      scale Λ n K * Gaussian.density (1+K) (n+1) γ p := by
  have h (z : Extra Λ n) : Melting.gauss (H K γ) (p,z) =
      exp (-(γ/2)*Gaussian.cost (Gaussian.field p)) *
      ∏ f : ↥(faces Λ), exp (-(1+K)*faceCost (totalCharge p f) (z f)) := by
    rw [Melting.gauss,H,raised_sample,neg_add,exp_add,neg_mul,← neg_mul (1+K),mul_sum,exp_sum]
  simp_rw [h]
  rw [integral_const_mul,count_pi (↥(faces Λ)),
    integral_fintype_prod_eq_prod (fun f : ↥(faces Λ) =>
      fun z : Fin n → T => exp (-(1+K)*faceCost (totalCharge p f) z))]
  simp_rw [sum_face (by positivity : 0 < 1+K),totalCharge,W_neg]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,scale,Gaussian.density,
    Gaussian.facesWeight,prod_subtype (faces Λ) (fun _ => Iff.rfl),mul_left_comm]

lemma integrate_block (hk : 0 < K) (γ : ℝ) (n : ℕ)
    (f : Sample Λ → ℝ) (hi : Integrable (fun p : Points Λ n => Melting.gauss (H K γ) p * f p.1)
      (refD Λ n)) :
    (∫ p, Melting.gauss (H K γ) p * f p.1 ∂refD Λ n) =
      scale Λ n K * ∫ p, Gaussian.density (1+K) (n+1) γ p * f p ∂reference Λ := by
  exact (integral_prod _ hi).trans (by
    simp only [integral_mul_const,charge_average hk]
    simp_rw [mul_assoc,integral_const_mul])

end Melting.Upper.Block

import Melting.Upper.Motion

/-! Cancellation of the unbounded real slope of the Legendre transform.
The resulting bound on the scalar contribution is quadratic in the
imaginary curl shift and has no volume term. -/
noncomputable section
open Orientation Real Finset
namespace Melting.Upper

variable {E F : Type} [Fintype E] [Fintype F] {κ K C t : ℝ} {n : ℕ}

def expo (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (t : ℝ)
    (c : F → E → ℝ) (q : F → CV) :=
  let u := adjoint c (tiltArray hk hu n q)
  (∑ i, -legendre hk hu n (q i)) - (t:ℂ)/2 * (∑ e, gram (u e) (u e))

def productAmp (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (q : F → CV) :=
  ∏ i, amplitude hk hu n (q i)/n

lemma gram_identity (a b : CV) :
    gram a a - gram b b = gram (a-b) (a-b) + 2*gram (a-b) b := by
  simp [gram,bil]; ring

lemma cross_term (c : F → E → ℝ) (t : ℝ) (x y b : F → CV) :
    ∑ i, bil (x i) ((b - faceMatrix t c y) i) =
      (∑ i, bil (x i) (b i)) - (t:ℂ) * ∑ e, gram (adjoint c y e) (adjoint c x e) := by
  rw [adjoint_identity]
  simp only [Pi.sub_apply,faceMatrix,smul_apply,ContinuousLinearMap.comp_apply,Pi.smul_apply,
    bil_sub,bil_smul,sum_sub_distrib,mul_sum]

lemma real_charge (u : V) (x : CV) (hx : proj x = 0) : (bil (liftR u) x).re = 0 := by
  have he : realPart x = 0 := liftR_inj (hx.trans liftR_zero.symm)
  simp [realPart,Prod.ext_iff] at he
  simp [liftR,bil,he]

variable {hk : 1 ≤ κ} {hu : κ ≤ K} {c : F → E → ℝ} {u : F → V} {q b : F → CV}

def residualLeg (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (u : F → V) (q : F → CV) (i : F) :=
  -legendre hk hu n (q i) + legendre hk hu n (liftR (u i)) +
    bil (tiltArray hk hu n (liftArray u) i) ((q-liftArray u) i)

lemma Motion.cancel (h : Motion hk hu n t c u q b) :
    let d := adjoint c (change hk hu n u q)
    expo hk hu n t c q - expo hk hu n t c (liftArray u) =
      (∑ i, residualLeg hk hu n u q i) -
      (∑ i, bil (tiltArray hk hu n (liftArray u) i) (b i)) -
      (t:ℂ)/2*(∑ e, gram (d e) (d e)) := by
  intro d
  let a := adjoint c (tiltArray hk hu n q)
  let a₀ := adjoint c (tiltArray hk hu n (liftArray u))
  have hd : d = a - a₀ := map_sub _ _ _
  have he : (∑ e, gram (a e) (a e)) - (∑ e, gram (a₀ e) (a₀ e)) =
      (∑ e, gram (d e) (d e)) + 2 * ∑ e, gram (d e) (a₀ e) := by
    rw [← sum_sub_distrib,mul_sum,← sum_add_distrib,hd]
    exact sum_congr rfl fun e _ => gram_identity _ _
  have hcross := cross_term c t (tiltArray hk hu n (liftArray u)) (change hk hu n u q) b
  rw [← h.equation] at hcross
  unfold expo residualLeg
  dsimp only
  rw [sum_add_distrib,hcross,sum_add_distrib]
  simp only [liftArray,sum_neg_distrib] at *
  unfold d a a₀ at *
  linear_combination -(t:ℂ)/2 * he

lemma Motion.expo_bound (h : Motion hk hu n t c u q b) (H : Parameters K t C n)
    (hb : realField b = 0) :
    (expo hk hu n t c q).re ≤ (expo hk hu n t c (liftArray u)).re +
      (4*legCost K + 576*t*tiltCost K^2)*l2 b := by
  let D := adjoint c (change hk hu n u q)
  have h₁ : (∑ i, residualLeg hk hu n u q i).re ≤ legCost K*l2 (q-liftArray u) := by
    rw [Complex.re_sum,l2,mul_sum]
    apply sum_le_sum
    intro i _
    exact (Complex.re_le_norm _).trans (legendre_cost hk hu H.hn
      (x := u i) (q := q i) ((norm_le_pi_norm _ i).trans h.close) H.width_ok)
  have h₂ : (∑ i, bil (tiltArray hk hu n (liftArray u) i) (b i)).re = 0 := by
    rw [Complex.re_sum]
    apply sum_eq_zero
    intro i _
    rw [tiltArray,liftArray,avg_lift,tilt_real]
    exact real_charge _ _ (congrFun hb i)
  have h₃ : ‖(t:ℂ)/2*(∑ e, gram (D e) (D e))‖ ≤ t/2 * (3*l2 D) := by
    rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos H.ht,Complex.norm_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by have := H.ht; positivity)
    rw [l2,mul_sum]
    apply (norm_sum_le _ _).trans
    exact sum_le_sum fun _ _ => (gram_bound _ _).trans_eq (by ring)
  have h₄ : l2 D ≤ 24*(16*tiltCost K^2*l2 b) :=
    (h.incidence.adj_l2 _).trans (mul_le_mul_of_nonneg_left (h.tilt_energy H) (by norm_num))
  have h₅ := (abs_le.mp ((Complex.abs_re_le_norm _).trans h₃)).1
  have hh := congrArg Complex.re h.cancel
  simp only [Complex.sub_re,h₂] at hh
  unfold D at *
  linarith only [h₁,h₅,hh,mul_le_mul_of_nonneg_left h₄ H.ht.le,
    mul_le_mul_of_nonneg_left (h.energy H) (legCost_pos K).le]

lemma Motion.amplitude_bound (h : Motion hk hu n t c u q b) (H : Parameters K t C n)
    (hb : realField b = 0) :
    ‖productAmp hk hu n q‖ ≤ ‖productAmp hk hu n (liftArray u)‖ *
      exp ((96*chartCost K*t*tiltSecond K + 4*ampSecond K)*l2 b) := by
  let v := q-liftArray u
  let r := fun i => chartCost K*‖realPart (v i)‖ + ampSecond K*‖v i‖^2
  have hs : ∑ i, r i ≤ (96*chartCost K*t*tiltSecond K + 4*ampSecond K)*l2 b := by
    have he : ∑ i, r i = chartCost K*l1 (realField v) + ampSecond K*l2 v := by
      simp only [r,l1,l2,realField,proj,norm_liftR,mul_sum,sum_add_distrib]
    rw [he]
    unfold v
    linarith only [mul_le_mul_of_nonneg_left (h.real_center H hb) (chartCost_nonneg K),
      mul_le_mul_of_nonneg_left (h.energy H) (ampSecond_nonneg K)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (exp_monotone hs) (norm_nonneg _))
  rw [productAmp,productAmp,norm_prod,norm_prod,exp_sum,← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [norm_div,norm_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (face_bounds hk hu H.hn (x := u i) (q := q i)
    ((norm_le_pi_norm _ i).trans h.close) H.width_ok).2.2 (norm_nonneg _)

def scalarCost (K t : ℝ) :=
  (96*chartCost K*t*tiltSecond K + 4*ampSecond K) + (4*legCost K + 576*t*tiltCost K^2)

lemma scalarCost_pos (K : ℝ) (ht : 0 < t) : 0 < scalarCost K t := by
  have := legCost_pos K
  have h := tiltSecond_pos K
  have h' := chartCost_nonneg K
  have h'' := ampSecond_nonneg K
  unfold scalarCost; positivity

theorem Motion.scalar (h : Motion hk hu n t c u q b) (H : Parameters K t C n)
    (hb : realField b = 0) :
    ‖scalarFactor hk hu n t c q‖ ≤
      ‖scalarFactor hk hu n t c (liftArray u)‖ * exp (scalarCost K t*l2 b) := by
  change ‖productAmp hk hu n q * Complex.exp (expo hk hu n t c q)‖ ≤
    ‖productAmp hk hu n (liftArray u)*Complex.exp (expo hk hu n t c (liftArray u))‖ * _
  rw [norm_mul,norm_mul,Complex.norm_exp,Complex.norm_exp]
  apply (mul_le_mul (h.amplitude_bound H hb) (exp_monotone (h.expo_bound H hb))
    (exp_nonneg _) (by positivity)).trans
  simp only [scalarCost,add_mul,exp_add]
  exact le_of_eq (by ring)

end Melting.Upper

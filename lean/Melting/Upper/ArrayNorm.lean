import Melting.Upper.Legendre

/-! Estimates with counting measure. The constants use the two absolute
incidence sums and do not involve the numbers of faces or edges. -/
noncomputable section
open Orientation Real Finset
namespace Melting.Upper

variable {E F : Type} [Fintype E] [Fintype F]

def l1 (x : E → CV) := ∑ i, ‖x i‖
def l2 (x : E → CV) := ∑ i, ‖x i‖^2
def realField (x : E → CV) := fun i => proj (x i)

lemma l1_nonneg (x : E → CV) : 0 ≤ l1 x := sum_nonneg fun _ _ => norm_nonneg _
lemma l2_nonneg (x : E → CV) : 0 ≤ l2 x := sum_nonneg fun _ _ => sq_nonneg _

lemma l1_smul (t : ℝ) (x : E → CV) : l1 ((t:ℂ) • x) = |t| * l1 x := by
  simp [l1,norm_smul,mul_sum]
lemma l2_smul (t : ℝ) (x : E → CV) : l2 ((t:ℂ) • x) = t^2*l2 x := by
  simp [l2,norm_smul,mul_pow,mul_sum]

lemma l2_sub (x y : E → CV) : l2 (x-y) ≤ 2*l2 x + 2*l2 y := by
  rw [l2,l2,l2,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [Pi.sub_apply]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (x i) (y i)) 2,
    sq_nonneg (‖x i‖-‖y i‖)]

omit [Fintype E] in
lemma realField_sub (x y : E → CV) : realField (x-y) = realField x - realField y := by
  funext i; simp [realField,proj,re_sub]
omit [Fintype E] in
lemma realField_smul (t : ℝ) (x : E → CV) :
    realField ((t:ℂ) • x) = (t:ℂ) • realField x := by
  funext i; simp [realField,proj,liftR,realPart]
omit [Fintype F] in
lemma realField_inc (c : F → E → ℝ) (x : E → CV) :
    realField (incidence c x) = incidence c (realField x) := by
  funext i
  change proj (∑ e, (c i e:ℂ) • x e) = ∑ e, (c i e:ℂ) • proj (x e)
  apply Prod.ext <;> simp [proj,liftR,realPart,Prod.fst_sum,Prod.snd_sum,Complex.re_sum]

omit [Fintype E] in
lemma realField_adj (c : F → E → ℝ) (y : F → CV) :
    realField (adjoint c y) = adjoint c (realField y) := by
  have h (v : CV) : proj (sharp v) = sharp (proj v) := by
    simp [proj,liftR,realPart,sharp,div_eq_mul_inv]
  funext e
  let b := fun (e : E) (f : F) => c f e
  change proj (sharp (incidence b y e)) = sharp (incidence b (realField y) e)
  rw [h,← realField_inc]
  rfl

lemma realField_matrix (c : F → E → ℝ) (t : ℝ) (y : F → CV) :
    realField (faceMatrix t c y) = faceMatrix t c (realField y) := by
  simp only [faceMatrix,smul_apply,ContinuousLinearMap.comp_apply,
    realField_smul,realField_inc,realField_adj]

private lemma weighted {c : E → ℝ} {D : ℝ} (h : ∑ i, |c i| ≤ D) (x : E → CV) :
    ‖∑ i, (c i:ℂ) • x i‖^2 ≤ D * (∑ i, |c i| *‖x i‖^2) := by
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun i => √|c i|) (fun i => √|c i| * ‖x i‖)
  simp only [← mul_assoc,← pow_two,mul_pow,Real.sq_sqrt (abs_nonneg _)] at hs
  have ht : ‖∑ i, (c i:ℂ) • x i‖ ≤ ∑ i, |c i| *‖x i‖ := by
    apply (norm_sum_le _ _).trans
    simp [norm_smul]
  apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
  apply hs.trans
  exact mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => by positivity)

theorem inc_l1 (c : F → E → ℝ) {B : ℝ} (hb : ∀ i, ∑ j, |c j i| ≤ B)
    (x : E → CV) : l1 (incidence c x) ≤ B*l1 x := by
  apply le_trans (b := ∑ j, ∑ i, |c j i| * ‖x i‖)
  · apply sum_le_sum
    intro j _
    change ‖∑ i, (c j i:ℂ) • x i‖ ≤ _
    apply (norm_sum_le _ _).trans
    simp [norm_smul]
  rw [sum_comm,l1,mul_sum]
  exact sum_le_sum fun i _ => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _)

theorem inc_l2 (c : F → E → ℝ) {B D : ℝ} (hb : ∀ i, ∑ j, |c j i| ≤ B)
    (hd : ∀ j, ∑ i, |c j i| ≤ D) (hD : 0 ≤ D) (x : E → CV) :
    l2 (incidence c x) ≤ D*B*l2 x := by
  apply (sum_le_sum (s := univ) (fun j _ => weighted (hd j) x)).trans
  rw [← mul_sum,sum_comm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hD
  rw [l2,mul_sum]
  exact sum_le_sum fun i _ => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)

variable {c : F → E → ℝ}
structure RowsOK (c : F → E → ℝ) : Prop where
  row : ∀ f, ∑ e, |c f e| ≤ 3
  col : ∀ e, ∑ f, |c f e| ≤ 2

lemma RowsOK.adj_l1 (h : RowsOK c) (y : F → CV) : l1 (adjoint c y) ≤ 6*l1 y := by
  have ht := inc_l1 (fun e i => c i e) h.row y
  have hb (e : E) : ‖adjoint c y e‖ ≤ 2*‖incidence (fun e i => c i e) y e‖ := sharp_bound _
  have he := sum_le_sum (s := univ) (fun e _ => hb e)
  rw [← mul_sum] at he
  unfold l1 at *
  linarith only [ht,he]

lemma RowsOK.adj_l2 (h : RowsOK c) (y : F → CV) : l2 (adjoint c y) ≤ 24*l2 y := by
  have ht := inc_l2 (fun e i => c i e) h.row h.col (by norm_num) y
  have hb (e : E) : ‖adjoint c y e‖^2 ≤ 4*‖incidence (fun e i => c i e) y e‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (sharp_bound _) 2).trans
    rw [mul_pow]; norm_num
  have he := sum_le_sum (s := univ) (fun e _ => hb e)
  rw [← mul_sum] at he
  unfold l2 at *
  linarith only [ht,he]

lemma RowsOK.matrix_l1 (h : RowsOK c) {t : ℝ} (ht : 0 < t) (y : F → CV) :
    l1 (faceMatrix t c y) ≤ 12*t*l1 y := by
  rw [faceMatrix,smul_apply,ContinuousLinearMap.comp_apply,l1_smul,abs_of_pos ht]
  have he := inc_l1 c h.col (adjoint c y)
  have hh : l1 (incidence c (adjoint c y)) ≤ 12*l1 y := by linarith only [he,h.adj_l1 y]
  linarith only [mul_le_mul_of_nonneg_left hh ht.le]

lemma RowsOK.matrix_l2 (h : RowsOK c) (t : ℝ) (y : F → CV) :
    l2 (faceMatrix t c y) ≤ (12*t)^2*l2 y := by
  rw [faceMatrix,smul_apply,ContinuousLinearMap.comp_apply,l2_smul]
  have he := inc_l2 c h.col h.row (by norm_num) (adjoint c y)
  have hh : l2 (incidence c (adjoint c y)) ≤ 144*l2 y := by linarith only [he,h.adj_l2 y]
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg t)]

end Melting.Upper

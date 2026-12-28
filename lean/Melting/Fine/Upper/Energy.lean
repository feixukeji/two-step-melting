import Melting.Fine.Upper.Profile

noncomputable section
open Orientation Real Finset
namespace Melting.Fine.Upper

structure Scale (θ h R s : ℝ) : Prop where
  pos : 0 < θ
  small : θ < 1/4
  inner : 4 ≤ h
  gap : 12 ≤ θ*h
  outer : h ≤ R
  large : R*h ≤ exp s
  nn : 0 ≤ s

def loss (θ : ℝ) := (1+θ)^4/(1-2*θ)
variable {θ h R s : ℝ}

lemma Scale.hp (H : Scale θ h R s) : 0 < h := by linarith [H.inner]
lemma Scale.rp (H : Scale θ h R s) : 0 < R := H.hp.trans_le H.outer
lemma Scale.tp (H : Scale θ h R s) : 0 < 1-2*θ := by linarith [H.small]

lemma window_nn {s r : ℝ} (hs : 0 ≤ s) : 0 ≤ window s r := by
  apply div_nonneg _ (sq_nonneg _)
  rw [sub_nonneg,exp_le_exp,neg_mul]
  exact neg_le_neg (mul_le_of_le_one_left (sq_nonneg _)
    (exp_le_one_iff.mpr (by linarith)))

lemma Scale.shell (H : Scale θ h R s) {r : ℝ} (hl : h ≤ r+1) (hu : r ≤ R+1) :
    1-2*θ ≤ window s r * (r+2)^2 := by
  have hh := H.inner
  have ht := H.pos
  have hr := H.outer
  have hm := H.gap
  have h₁ : exp (-2*s)*(r+2)^2 ≤ θ := by
    rw [show -2*s = -(2*s) by ring,exp_neg,show exp (2*s) = exp s ^ 2 by
      rw [← exp_nat_mul]; norm_num,inv_mul_le_iff₀ (by positivity)]
    have hv : r+2 ≤ 2*R := by linarith
    have hw : 4 ≤ h^2*θ := by nlinarith [mul_le_mul_of_nonneg_left hm H.hp.le]
    have ha := pow_le_pow_left₀ (mul_pos H.rp H.hp).le H.large 2
    rw [mul_pow] at ha
    linarith only [mul_le_mul_of_nonneg_right ha ht.le,mul_le_mul_of_nonneg_left hw
      (sq_nonneg R),pow_le_pow_left₀ (by linarith : 0 ≤ r+2) hv 2]
  have h₂ : exp (-(r+2)^2) ≤ θ := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have hb : h ≤ exp ((r+2)^2) := by nlinarith [add_one_le_exp ((r+2)^2)]
    linarith [mul_le_mul_of_nonneg_left hb ht.le]
  rw [window,div_mul_cancel₀ _ (pow_ne_zero _ (show r+2 ≠ 0 by linarith))]
  rw [neg_mul]
  linarith [add_one_le_exp (-(exp (-2*s)*(r+2)^2))]

lemma row_estimate {z y : T} (H : Scale θ h R s)
    (hl : h ≤ radius z y+1) (hu : radius z y ≤ R+1) :
    ∑ i : Fin 3, grad (height z h R) (y,i)^2 ≤
      (3/2)*loss θ * window s (radius z y) := by
  let r := radius z y
  let A := ∑ i : Fin 3, grad (height z h R) (y,i)^2
  have hr : 1 < r := by unfold r; linarith [H.inner]
  have hh : 0 < r-1 := by linarith
  have ht := H.pos
  have hd : A * (2*(r-1)^2)^2 ≤ 6*(r+1)^2 := by
    unfold A
    rw [sum_mul]
    apply le_trans _ (delta_sum z y)
    apply sum_le_sum
    intro i _
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀
      (mul_nonneg (abs_nonneg _) (by positivity)) (ring_grad (R := R) H.hp hr i) 2
  have h₁ : r+2 ≤ (1+θ)*(r-1) := by
    have h' : h ≤ r+1 := hl
    nlinarith [H.gap,H.small]
  have h₂ : A*(r+2)^2 ≤ 3/2*(1+θ)^4 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (2*(r-1)^2)^2)
    have h₃ := mul_le_mul_of_nonneg_right hd (sq_nonneg (r+2))
    have h₄ := pow_le_pow_left₀ (by linarith : 0 ≤ r+2) h₁ 4
    have h₅ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by linarith : 0 ≤ r+1) (by linarith : r+1 ≤ r+2) 2) (sq_nonneg (r+2))
    linarith only [h₃,h₄,h₅]
  change A ≤ (3/2)*loss θ*window s r
  apply le_of_mul_le_mul_right _ (show 0 < (r+2)^2 by nlinarith)
  rw [mul_assoc,loss,← mul_div_assoc]
  apply h₂.trans
  rw [div_mul_eq_mul_div _ (1-2*θ),le_div_iff₀ H.tp]
  exact mul_le_mul_of_nonneg_left (H.shell hl hu) (by positivity)

lemma height_out {x z : T} (hr : 0 < R) (hx : R ≤ radius z x) : height z h R x = 0 :=
  max_eq_left (sub_nonpos.mpr (log_le_log hr (hx.trans (le_max_right _ _))))

lemma Scale.row (H : Scale θ h R s) (z y : T) :
    ∑ i : Fin 3, grad (height z h R) (y,i)^2 ≤
      (3/2)*loss θ * window s (radius z y) := by
  by_cases hl : h ≤ radius z y+1 ∧ radius z y ≤ R+1
  · exact row_estimate H hl.1 hl.2
  have he (i) : grad (height z h R) (y,i) = 0 := by
    obtain ⟨ht,hh⟩ := near z y i
    rw [abs_le] at ht hh
    by_cases hu : h ≤ radius z y+1
    · have h₁ := lt_of_not_ge (show ¬ radius z y ≤ R+1 from fun hh => hl ⟨hu,hh⟩)
      rw [grad,height_out H.rp (by linarith : R ≤ radius z (head (y,i))),
        height_out H.rp (by linarith : R ≤ radius z (tail (y,i))),sub_self]
    · rw [grad,height,height,max_eq_left (by linarith : radius z (head (y,i)) ≤ h),
        max_eq_left (by linarith : radius z (tail (y,i)) ≤ h),sub_self]
  simp only [he,zero_pow (by decide : 2 ≠ 0),sum_const_zero]
  have ht := H.tp
  exact mul_nonneg (by unfold loss; positivity) (window_nn H.nn)

theorem Scale.energy (H : Scale θ h R s) (Λ : Region) (z : T) :
    dirichlet Λ (height z h R) ≤ (3*π/area*loss θ)*s := by
  let D := (edges Λ).image Prod.fst
  have ht : edges Λ ⊆ D ×ˢ (univ : Finset (Fin 3)) := fun e he =>
    mem_product.mpr ⟨mem_image_of_mem _ he,mem_univ _⟩
  unfold dirichlet
  apply le_trans (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _))
  rw [sum_product]
  apply le_trans (sum_le_sum fun y _ => H.row z y)
  rw [← mul_sum]
  have hp := H.tp
  exact (mul_le_mul_of_nonneg_left (window_sum z D H.nn)
    (by unfold loss; positivity : 0 ≤ 3/2*loss θ)).trans_eq (by ring)

end Melting.Fine.Upper

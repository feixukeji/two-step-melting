import Melting.Upper.Recenter

/-! The simultaneous centering matrix for a finite oriented incidence array.
In lattice coordinates the metric is [[1,1/2],[1/2,1]]. Its inverse occurs
exactly once between C and its transpose. -/
noncomputable section
open Orientation Real Finset
namespace Melting.Upper

def bil (x y : CV) := x.1*y.1 + x.2*y.2
def gram (x y : CV) := bil x y + (x.1*y.2 + x.2*y.1)/2
def sharp (x : CV) : CV := ((4*x.1-2*x.2)/3,(4*x.2-2*x.1)/3)

lemma gram_sharp (x y : CV) : gram x (sharp y) = bil y x := by
  unfold gram sharp bil; dsimp; ring

lemma gram_real (v : V) : gram (liftR v) (liftR v) = (Orientation.sq (cart v):ℂ) := by
  have he : Orientation.sq (cart v) = v.1^2+v.1*v.2+v.2^2 := by
    unfold Orientation.sq dot cart; dsimp
    linear_combination (v.2^2/4)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [he]
  simp [gram,bil,liftR]
  ring

lemma sharp_bound (x : CV) : ‖sharp x‖ ≤ 2*‖x‖ := by
  have h (a b : ℂ) (ha : ‖a‖ ≤ ‖x‖) (hb : ‖b‖ ≤ ‖x‖) :
      ‖(4*a-2*b)/3‖ ≤ 2*‖x‖ := by
    rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<3)]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_ofNat]
    linarith
  rw [Prod.norm_def (sharp x)]
  exact max_le (h _ _ (norm_fst_le _) (norm_snd_le _)) (h _ _ (norm_snd_le _) (norm_fst_le _))

variable {E F : Type} [Fintype E] [Fintype F]

def incidence (c : F → E → ℝ) : (E → CV) →L[ℂ] (F → CV) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u i => ∑ e, (c i e:ℂ) • u e
    map_add' := by intro u v; funext i; simp [smul_add,sum_add_distrib]
    map_smul' := by
      intro t u; funext i
      simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
      exact sum_congr rfl fun e _ => smul_comm _ _ _ }

def adjoint (c : F → E → ℝ) : (F → CV) →L[ℂ] (E → CV) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun h e => sharp (incidence (fun i j => c j i) h e)
    map_add' := by
      intro u v; funext i
      rw [map_add,Pi.add_apply,Pi.add_apply]
      apply Prod.ext <;> simp [sharp] <;> ring
    map_smul' := by
      intro t u; funext i
      simp only [map_smul,Pi.smul_apply,RingHom.id_apply]
      apply Prod.ext <;> simp [sharp] <;> ring }

lemma adjoint_identity (c : F → E → ℝ) (u : E → CV) (h : F → CV) :
    ∑ e, gram (u e) (adjoint c h e) = ∑ i, bil (h i) (incidence c u i) := by
  change ∑ e, gram (u e) (sharp (∑ i, (c i e:ℂ) • h i)) =
    ∑ i, bil (h i) (∑ e, (c i e:ℂ) • u e)
  simp only [gram_sharp,bil,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,sum_mul,mul_sum,← Finset.sum_add_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro e _
  ring

omit [Fintype F] in
lemma incidence_real (c : F → E → ℝ) (x : E → V) :
    incidence c (liftArray x) = liftArray (fun i => ∑ e, c i e • x e) := by
  funext i
  change ∑ e, (c i e:ℂ) • liftR (x e) = liftR (∑ e, c i e • x e)
  apply Prod.ext <;> simp [liftR,Prod.fst_sum,Prod.snd_sum]

lemma inc_bound (c : F → E → ℝ) {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ i, ∑ e, |c i e| ≤ D) (u : E → CV) : ‖incidence c u‖ ≤ D*‖u‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  change ‖∑ e, (c i e:ℂ) • u e‖ ≤ _
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))
  rw [sum_mul]
  apply sum_le_sum
  intro e _
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (abs_nonneg _)

def faceMatrix (t : ℝ) (c : F → E → ℝ) := (t:ℂ) • ((incidence c).comp (adjoint c))

lemma faceMatrix_real (t : ℝ) (c : F → E → ℝ) (x : F → V) :
    ∃ y, faceMatrix t c (liftArray x) = liftArray y := by
  let a := fun e => ∑ i, c i e • x i
  let b := fun e => ((4*(a e).1 - 2*(a e).2)/3,(4*(a e).2 - 2*(a e).1)/3)
  have he : adjoint c (liftArray x) = liftArray b := by
    funext e
    change sharp (incidence (fun e i => c i e) (liftArray x) e) = liftR (b e)
    rw [incidence_real]
    change sharp (liftR (a e)) = liftR (b e)
    simp [sharp,b,liftR]
  refine ⟨fun i => t • ∑ e, c i e • b e,?_⟩
  rw [faceMatrix,smul_apply,ContinuousLinearMap.comp_apply,he,incidence_real]
  funext i
  simp [liftArray,liftR]

theorem faceMatrix_small (K : ℝ) {t : ℝ} (ht : 0 < t) (c : F → E → ℝ)
    (hr : ∀ i, ∑ e, |c i e| ≤ 3) (hc : ∀ e, ∑ i, |c i e| ≤ 2) {n : ℕ}
    (hn : 0 < n) (h₁ : 2/(n:ℝ) ≤ width K) (h₂ : 48*t*tiltCost K ≤ n) :
    SmallMap (faceMatrix t c) K n := by
  refine ⟨h₁,hn,faceMatrix_real _ _,fun x => ?_⟩
  have ha : ‖adjoint c x‖ ≤ 4*‖x‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro e
    apply (sharp_bound _).trans
    have h := (norm_le_pi_norm _ e).trans (inc_bound (fun e i => c i e) (by norm_num) hc x)
    linarith
  rw [faceMatrix,smul_apply,ContinuousLinearMap.comp_apply,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show 12*t ≤ (n:ℝ)/(4*tiltCost K) by
      have hp := tilt_pos K
      rw [le_div_iff₀ (by positivity)]
      linarith) (norm_nonneg x))
  apply (mul_le_mul_of_nonneg_left (inc_bound c (by norm_num) hr _) ht.le).trans
  linarith only [mul_le_mul_of_nonneg_left ha ht.le]

end Melting.Upper

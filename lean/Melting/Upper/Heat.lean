import Melting.Upper.Simultaneous

/-! Gaussian lattice sums in the metric of the triangular lattice.
We normalize by the supremum of the periodization on the real plane.
This constant cancels in every finite-volume ratio. -/
noncomputable section
open Orientation Real
namespace Melting.Upper

def metricSq (x : V) := x.1^2+x.1*x.2+x.2^2
def bell (t : ℝ) (w : CV) := Complex.exp (-gram w w / (2*(t:ℂ)))
def liftHeat (t : ℝ) (w : CV) (i : T) := bell t (liftR (vec i)+w)
def thetaSum (t : ℝ) (w : CV) := ∑' i, liftHeat t w i
def peak (t : ℝ) := sSup (Set.range fun x => ‖thetaSum t (liftR x)‖)

lemma metric_upper (x : V) : metricSq x ≤ 3*‖x‖^2 := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le x) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le x) 2
  rw [Real.norm_eq_abs,sq_abs] at h₁ h₂
  unfold metricSq
  linarith [sq_nonneg (x.1-x.2)]

lemma metric_nonneg (x : V) : 0 ≤ metricSq x := by
  unfold metricSq
  linarith only [sq_nonneg x.1,sq_nonneg x.2,sq_nonneg (x.1+x.2)]

lemma metric_shift (x y : V) : metricSq x / 2 - metricSq y ≤ metricSq (x+y) := by
  have h := metric_nonneg (x+2 • y)
  simp [metricSq] at h ⊢
  linarith

lemma metric_lower (i : T) : taxicab i^2 / 4 ≤ metricSq (vec i) := by
  simp only [metricSq,vec,taxicab,Int.norm_eq_abs]
  linarith only [sq_nonneg (|(i.1:ℝ)| - |(i.2:ℝ)|),sq_abs (i.1:ℝ),sq_abs (i.2:ℝ),
    sq_nonneg ((i.1:ℝ)+(i.2:ℝ))]

lemma bell_norm (t : ℝ) (w : CV) :
    ‖bell t w‖ = exp ((-metricSq (realPart w)+metricSq (imaginary w))/(2*t)) := by
  rw [bell,Complex.norm_exp,← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_mul,Complex.div_ofReal_re]
  congr 2
  simp [gram,bil,metricSq,realPart,imaginary,div_eq_mul_inv]
  ring

lemma bell_real (t : ℝ) (x : V) : bell t (liftR x) = (exp (-metricSq x/(2*t)):ℂ) := by
  rw [bell,gram_real,Complex.ofReal_exp]
  have he : Orientation.sq (cart x) = metricSq x := by
    simp [Orientation.sq,cart,dot,metricSq]
    linear_combination (x.2^2/4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [he]
  push_cast; rfl

lemma re_norm (w : CV) : ‖realPart w‖ ≤ ‖w‖ := by
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le_max (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)

lemma im_norm (w : CV) : ‖imaginary w‖ ≤ ‖w‖ := by simpa using imaginary_le w 0

@[simp] lemma re_lift_add (v : V) (w : CV) : realPart (liftR v+w) = v+realPart w := by
  ext <;> simp [realPart,liftR]
@[simp] lemma im_lift_add (v : V) (w : CV) : imaginary (liftR v+w) = imaginary w := by
  ext <;> simp [imaginary,liftR]

def momentLoss (t R : ℝ) := 3*R^2/t + 100*t + 4*R

lemma heat_moment {t R : ℝ} (ht : 0 < t) {w : CV} (hw : ‖w‖ ≤ R) (i : T) :
    ‖liftHeat t w i‖ * (1+‖vec i + realPart w‖)^4 ≤ exp (momentLoss t R-taxicab i) := by
  have hx := (re_norm w).trans hw
  have hy := (im_norm w).trans hw
  have h₁ : metricSq (realPart w) ≤ 3*R^2 :=
    (metric_upper _).trans (by gcongr)
  have h₂ : metricSq (imaginary w) ≤ 3*R^2 :=
    (metric_upper _).trans (by gcongr)
  have hl := metric_shift (vec i) (realPart w)
  have he : 1+‖vec i + realPart w‖ ≤ exp (taxicab i+R) := by
    linarith only [norm_add_le (vec i) (realPart w),vec_le i,hx,add_one_le_exp (taxicab i+R)]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 4) (norm_nonneg _)).trans
  rw [liftHeat,bell_norm,re_lift_add,im_lift_add,← exp_nat_mul,← exp_add,exp_le_exp]
  unfold momentLoss
  push_cast
  field_simp
  linarith only [h₁,h₂,hl,metric_lower i,sq_nonneg (taxicab i - 40*t)]

lemma heat_tail {t R : ℝ} (ht : 0 < t) {w : CV} (hw : ‖w‖ ≤ R) (i : T) :
    ‖liftHeat t w i‖ ≤ exp (momentLoss t R-taxicab i) :=
  (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by simp))).trans (heat_moment ht hw i)

lemma heat_sum {t : ℝ} (ht : 0 < t) (w : CV) : HasSum (liftHeat t w) (thetaSum t w) :=
  ((massBound_sum _).summable.of_norm_bounded (heat_tail ht (le_refl ‖w‖))).hasSum

lemma theta_holo {t : ℝ} (ht : 0 < t) {s : Set ℂ} (hs : IsOpen s)
    {f : ℂ → CV} (hf : DifferentiableOn ℂ f s) {R : ℝ} (hb : ∀ z ∈ s, ‖f z‖ ≤ R) :
    DifferentiableOn ℂ (fun z => thetaSum t (f z)) s := by
  refine Complex.differentiableOn_tsum_of_summable_norm
    (F := fun i z => liftHeat t (f z) i) (massBound_sum (momentLoss t R)).summable
    ?_ hs (fun i z hz => heat_tail ht (hb z hz) i)
  intro i
  unfold liftHeat bell gram bil
  fun_prop

lemma theta_periodic (t : ℝ) (w : CV) (j : T) :
    thetaSum t (liftR (vec j)+w) = thetaSum t w := by
  unfold thetaSum
  rw [← (Equiv.addRight j).tsum_eq (liftHeat t w)]
  simp [liftHeat,add_assoc]

lemma reduce_cell (x : V) : ∃ j : T, ‖x-vec j‖ ≤ 1 := by
  refine ⟨(⌊x.1⌋,⌊x.2⌋),?_⟩
  simp only [Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub,vec,Real.norm_eq_abs,abs_le]
  constructor <;> constructor <;> linarith [Int.floor_le x.1,Int.floor_le x.2,
    Int.lt_floor_add_one x.1,Int.lt_floor_add_one x.2]

lemma peak_bounded {t : ℝ} (ht : 0 < t) :
    BddAbove (Set.range fun x => ‖thetaSum t (liftR x)‖) := by
  refine ⟨massBound (momentLoss t 1),?_⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨j,hj⟩ := reduce_cell x
  have he : thetaSum t (liftR x) = thetaSum t (liftR (x-vec j)) := by
    simpa using theta_periodic t (liftR (x-vec j)) j
  dsimp only
  rw [he]
  exact (heat_sum ht _).norm_le_of_bounded (massBound_sum _)
    (heat_tail ht (by rwa [norm_liftR]))

lemma theta_le_peak {t : ℝ} (ht : 0 < t) (x : V) :
    ‖thetaSum t (liftR x)‖ ≤ peak t := le_csSup (peak_bounded ht) ⟨x,rfl⟩

lemma theta_real {t : ℝ} (ht : 0 < t) (x : V) :
    thetaSum t (liftR x) = (‖thetaSum t (liftR x)‖:ℂ) ∧
    HasSum (fun i => ‖liftHeat t (liftR x) i‖) ‖thetaSum t (liftR x)‖ := by
  let f := fun i => ‖liftHeat t (liftR x) i‖
  have he (i : T) : liftHeat t (liftR x) i = (f i:ℂ) := by
    simp only [f,liftHeat,← liftR_add,bell_real,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  have hh : thetaSum t (liftR x) = Complex.ofReal (∑' i, f i) := by
    rw [thetaSum,Complex.ofReal_tsum]
    exact tsum_congr he
  have hn : ‖thetaSum t (liftR x)‖ = ∑' i, f i := by
    rw [hh,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg (fun _ => norm_nonneg _))]
  rw [hn]
  exact ⟨hh,(heat_sum ht (liftR x)).summable.norm.hasSum⟩

lemma peak_pos {t : ℝ} (ht : 0 < t) : 0 < peak t := by
  have hs := (theta_real ht 0).2
  apply lt_of_lt_of_le _ (theta_le_peak ht 0)
  rw [← hs.tsum_eq]
  apply lt_of_lt_of_le _ (hs.summable.le_tsum 0 fun _ _ => norm_nonneg _)
  exact norm_pos_iff.mpr (Complex.exp_ne_zero _)

end Melting.Upper

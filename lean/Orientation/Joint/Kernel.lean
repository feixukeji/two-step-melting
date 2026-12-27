import Orientation.Joint.Local
import Orientation.Symmetrize

/-! Positive comparison on a finite family of samples. The index set can have
repetitions in its map to the sample space. No topology on that space is used. -/
noncomputable section
open Real MeasureTheory
namespace Orientation.Joint

variable {ι : Type} [Fintype ι]

def waveSum (k : ι → ι → ℝ) (x : ι → ℝ) :=
  ∑ i, ∑ j, k i j * cos (x i - x j)

def Compare (k : ι → ι → ℝ) (u : ι → ℝ) (r : ℝ) : Prop :=
  ∀ x, 0 ≤ waveSum k x ∧ ∀ l : ℝ,
    2 * exp (-r) * waveSum k x ≤
    exp l * waveSum k (x+u) + exp (-l) * waveSum k (x-u)

lemma start : Compare (ι := ι) (fun _ _ => 1) 0 0 := by
  intro x
  have hp : 0 ≤ waveSum (fun _ _ => 1) x := by
    have h : waveSum (fun _ _ => 1) x = (∑ i, cos (x i)) ^ 2 + (∑ i, sin (x i)) ^ 2 := by
      simp [waveSum,cos_sub,pow_two,Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib]
      congr 1 <;> exact Finset.sum_comm
    rw [h]; positivity
  refine ⟨hp,fun l => ?_⟩
  rw [add_zero,sub_zero,← add_mul,neg_zero,exp_zero,mul_one]
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp l,add_one_le_exp (-l)]) hp

variable {k g : ι → ι → ℝ} {u v : ι → ℝ} {r d : ℝ}

lemma Compare.weaken (h : Compare k u r) (hr : r ≤ d) : Compare k u d := by
  intro x
  obtain ⟨hp,hx⟩ := h x
  exact ⟨hp,fun l => le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hr)) (by norm_num)) hp) (hx l)⟩

lemma Compare.add (h : Compare k u r) (h' : Compare g u r) :
    Compare (fun i j => k i j + g i j) u r := by
  have he (x : ι → ℝ) : waveSum (fun i j => k i j + g i j) x =
      waveSum k x + waveSum g x := by simp [waveSum,add_mul,Finset.sum_add_distrib]
  intro x
  simp only [he]
  exact ⟨add_nonneg (h x).1 (h' x).1,fun l => by linarith only [(h x).2 l,(h' x).2 l]⟩

lemma Compare.scale (h : Compare k u r) {a : ℝ} (ha : 0 ≤ a) :
    Compare (fun i j => a * k i j) u r := by
  have he (x : ι → ℝ) : waveSum (fun i j => a * k i j) x = a * waveSum k x := by
    simp [waveSum,mul_assoc,Finset.mul_sum]
  intro x
  simp only [he]
  exact ⟨mul_nonneg ha (h x).1,fun l => by linarith only [mul_le_mul_of_nonneg_left ((h x).2 l) ha]⟩

lemma Compare.phase (h : Compare k u r)
    (he : ∀ i j, k i j ≠ 0 → ∃ n : ℤ, v i - v j = u i - u j + n * (2*π)) :
    Compare k v r := by
  have hh (x : ι → ℝ) :
      waveSum k (x+v) = waveSum k (x+u) ∧ waveSum k (x-v) = waveSum k (x-u) := by
    constructor <;> apply Finset.sum_congr rfl <;> intro i _ <;>
      apply Finset.sum_congr rfl <;> intro j _ <;> by_cases hz : k i j = 0
    · simp [hz]
    · obtain ⟨n,hn⟩ := he i j hz
      rw [show (x+v) i - (x+v) j = (x+u) i - (x+u) j + n*(2*π) by
        simp only [Pi.add_apply]; linarith,cos_add_int_mul_two_pi]
    · simp [hz]
    · obtain ⟨n,hn⟩ := he i j hz
      rw [show (x-v) i - (x-v) j = (x-u) i - (x-u) j - n*(2*π) by
        simp only [Pi.sub_apply]; linarith,cos_sub_int_mul_two_pi]
  exact fun x => ⟨(h x).1,fun l => by rw [(hh x).1,(hh x).2]; exact (h x).2 l⟩

private lemma pointwise {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : (exp (-d) * c)^2 ≤ a*b) (h : Compare k u r) (x : ι → ℝ) (l : ℝ) :
    2 * exp (-(r+d)) * (c * waveSum k x) ≤
      exp l * (a * waveSum k (x+u)) + exp (-l) * (b * waveSum k (x-u)) := by
  let t := √(a*b)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t^2 = a*b := sq_sqrt (by positivity)
  have hle : exp (-d) * c ≤ t := le_sqrt_of_sq_le hd
  have h₁ := mul_le_mul_of_nonneg_left ((h x).2 (l+log (a/t))) ht.le
  have hab : t * (a/t)⁻¹ = b := by field_simp; nlinarith only [ht']
  rw [neg_add,exp_add,exp_add,exp_neg (log _),exp_log (by positivity)] at h₁
  calc
    _ = (exp (-d)*c) * (2 * exp (-r) * waveSum k x) := by rw [neg_add,exp_add]; ring
    _ ≤ t * (2 * exp (-r) * waveSum k x) :=
      mul_le_mul_of_nonneg_right hle (mul_nonneg (by positivity) (h x).1)
    _ ≤ _ := h₁
    _ = _ := by
      rw [mul_add,← mul_assoc t, mul_left_comm t (exp l),mul_div_cancel₀ _ ht.ne',
        ← mul_assoc t,mul_left_comm t (exp (-l)),hab]
      ring

private lemma integrate_wave {μ : Measure ℝ} {w : ℝ → ℝ}
    (hw : Integrable w μ) (p x : ι → ℝ) {C : ℝ}
    (hf : ∀ i j y, (∫ t, w t * cos (y + t * (p i - p j)) ∂μ) =
      C * g i j * cos (y + (v i - v j))) :
    Integrable (fun t => w t * waveSum k (x + t • p)) μ ∧
      (∫ t, w t * waveSum k (x + t • p) ∂μ) =
        C * waveSum (fun i j => k i j * g i j) (x+v) := by
  let f (i j : ι) (t : ℝ) := k i j * (w t * cos (x i - x j + t * (p i - p j)))
  have hi (i j : ι) : Integrable (f i j) μ := by
    apply Integrable.const_mul
    apply hw.norm.mono' (hw.aestronglyMeasurable.mul (by fun_prop :
      Measurable fun t : ℝ => cos (x i - x j + t * (p i - p j))).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun t => by
      rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (cos _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)
  have heq (t : ℝ) : w t * waveSum k (x + t • p) = ∑ i, ∑ j, f i j t := by
    simp only [waveSum,Finset.mul_sum,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show x i + t * p i - (x j + t * p j) = x i - x j + t * (p i - p j) by ring]
    exact mul_left_comm _ _ _
  simp_rw [heq]
  have his (i : ι) : Integrable (fun t => ∑ j, f i j t) μ :=
    integrable_finsetSum _ (fun j _ => hi i j)
  refine ⟨integrable_finsetSum _ (fun i _ => his i),?_⟩
  rw [integral_finsetSum _ (fun i _ => his i),waveSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold f
  rw [integral_const_mul,hf]
  simp only [Pi.add_apply]
  rw [show x i + v i - (x j + v j) = x i - x j + (v i - v j) by ring]
  ring

theorem Compare.integrate (h : Compare k u r) (p : ι → ℝ) (μ : Measure ℝ)
    (w : ℝ → ℝ → ℝ) (C : ℝ) (hC : 0 < C)
    (hi : ∀ s, Integrable (w s) μ) (hp : ∀ s t, 0 < w s t)
    (hd : ∀ t, (exp (-d) * w 0 t)^2 ≤ w 1 t * w (-1) t)
    (hf : ∀ s i j y, (∫ t, w s t * cos (y + t * (p i - p j)) ∂μ) =
      C * g i j * cos (y + ((s • v) i - (s • v) j))) :
    Compare (fun i j => k i j * g i j) (u+v) (r+d) := by
  intro x
  have ht (s : ℝ) (z : ι → ℝ) := integrate_wave (k := k) (hi s) p z (hf s)
  have hz := ht 0 x
  have ha := ht 1 (x+u)
  have hb := ht (-1) (x-u)
  simp only [zero_smul,one_smul,neg_smul,add_zero,← sub_eq_add_neg,
    add_assoc,sub_sub] at hz ha hb
  constructor
  · apply nonneg_of_mul_nonneg_right _ hC
    rw [← hz.2]
    exact integral_nonneg fun t => mul_nonneg (hp _ _).le (h _).1
  intro l
  have hh := integral_mono (hz.1.const_mul (2 * exp (-(r+d))))
    ((ha.1.const_mul (exp l)).add (hb.1.const_mul (exp (-l)))) (fun t => by
      simp only [Pi.add_apply]
      convert pointwise (hp 1 t) (hp (-1) t) (hd t) h (x+t • p) l using 1
      rw [← add_assoc,add_right_comm x u,sub_add_eq_add_sub])
  simp only [Pi.add_apply] at hh
  rw [integral_add (ha.1.const_mul _) (hb.1.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul,hz.2,ha.2,hb.2] at hh
  apply le_of_mul_le_mul_left _ hC
  linarith only [hh]

end Orientation.Joint

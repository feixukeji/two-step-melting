import Melting.Sector
import Melting.ElasticRows

noncomputable section
open Orientation Orientation.Joint MeasureTheory Real
open scoped ENNReal
namespace Melting

variable {w β : ℝ} {Λ : Region}

def activeField (Λ : Region) : (Edge → V) →ₗ[ℝ] (Edge → V) where
  toFun X := cut (edges Λ) X
  map_add' X Y := by
    funext e; by_cases h : e ∈ edges Λ <;> simp [cut,h]
  map_smul' r X := by
    funext e; by_cases h : e ∈ edges Λ <;> simp [cut,h]

def obs₀ (x y : T) (α : ℝ) : (Edge → V) →ₗ[ℝ] ℝ := α • (spin x - spin y)
def expo (w β α : ℝ) := (1+α^2) * (128*518400) / min (β/2) (β*w)

lemma expo_pos (hw : 0 < w) (hb : 0 < β) (α : ℝ) : 0 < expo w β α := by
  unfold expo; positivity

theorem test_bound (hw : 0 < w) (hb : 0 < β) (α : ℝ) (x y : T) (X : Edge → V)
    (hx : ∀ e, e ∉ edges Λ → X e = 0) :
    (obs₀ x y α X)^2 ≤ (expo w β α * log (2+radius x y)) * ‖elasticRows Λ w β X‖^2 := by
  let c := min (β/2) (β*w)
  have hc : 0 < c := by unfold c; positivity
  have he : c * quad Λ X ≤ ‖elasticRows Λ w β X‖^2 := by
    rw [elastic_norm Λ hw hb,quad,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg' _))
  have hr : 0 ≤ radius x y := sqrt_nonneg _
  have hl : 0 ≤ log (2 + radius x y) := log_nonneg (by linarith)
  simp only [obs₀,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_right (show α^2 ≤ 1+α^2 by linarith) (sq_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_left (spin_variation Λ X hx x y) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left he (mul_nonneg (expo_pos hw hb α).le hl))
  unfold expo; unfold c at *
  exact le_of_eq (by field_simp)

def sampleB (z : Sample Λ) := B (fill Λ 0 z)

lemma sampleB_sub (x y : Sample Λ) : sampleB (x-y) = sampleB x - sampleB y := by
  have h (i : T) : u (fill Λ 0 (x-y)) i = u (fill Λ 0 x) i - u (fill Λ 0 y) i := by
    by_cases hi : i ∈ Λ <;> ext <;> simp [u,cart,fill,hi] <;> ring
  have hs (e : Edge) : (fill Λ 0 (x-y)).2 e = (fill Λ 0 x).2 e - (fill Λ 0 y).2 e := by
    by_cases he : e ∈ edges Λ <;> simp [fill,he]
  funext e
  simp only [sampleB,B,d,h,hs,lat_sub,Pi.sub_apply]; abel

lemma density_zero (hw : 0 < w) (hb : 0 < β) (z : Sample Λ) :
    density Λ (quadratic w) β 0 0 0 z = exp (-‖elasticRows Λ w β (sampleB z)‖^2) := by
  rw [density,weight_factor,elastic_norm Λ hw hb]
  have he (f) : atom (quadratic w) β (q (fill Λ 0 z) f) =
      exp (-β * (w * Orientation.sq (curl (sampleB z) f))) := by
    simp only [atom,quadratic,sampleB,curl_B,ENNReal.ofReal_ne_top,ite_false,ENNReal.toReal_ofReal
      (mul_nonneg hw.le (sq_nonneg' _))]; simp [Orientation.sq,dot]
  simp_rw [he]
  rw [← exp_sum,← exp_add,← Finset.mul_sum,← Finset.mul_sum]
  simp [elastic,sampleB]; ring_nf

lemma active_sample (z : Sample Λ) : activeField Λ (sampleB z) = sampleB z := by
  funext e
  by_cases h : e ∈ edges Λ
  · simp [activeField,cut,h]
  · simp [activeField,cut,h,sampleB,inactive_B z e h]

lemma spin_sample (α : ℝ) (x y : T) (z : Sample Λ) :
    α * (omega x (fill Λ 0 z) - omega y (fill Λ 0 z)) =
      (obs₀ x y α).comp (activeField Λ) (sampleB z) := by
  rw [LinearMap.comp_apply, active_sample]
  simp [obs₀,spin_apply,sampleB,omega]

lemma angular_kernel (hw : 0 < w) (hb : 0 < β) (α : ℝ) (x y : T) (N : ℕ)
    (r : Fin N → Sample Λ) :
    0 ≤ ∑ i, ∑ j, density Λ (quadratic w) β 0 0 0 (r i-r j) *
      (cos (α * (omega x (fill Λ 0 (r i-r j)) - omega y (fill Λ 0 (r i-r j)))) -
        exp (-(expo w β α * log (2+radius x y)/4))) := by
  let A := (elasticRows Λ w β).comp (activeField Λ)
  let F := (obs₀ x y α).comp (activeField Λ)
  let M := expo w β α * log (2+radius x y)
  have hM : 0 ≤ M := mul_nonneg (expo_pos hw hb _).le (log_nonneg
    (by linarith [show 0 ≤ radius x y from sqrt_nonneg _]))
  have h (X) : F X ^ 2 ≤ M * ‖A X‖^2 :=
    test_bound (Λ := Λ) hw hb α x y (activeField Λ X) (fun e he => by simp [activeField,cut,he])
  have he (z : Sample Λ) : density Λ (quadratic w) β 0 0 0 z = exp (-‖A (sampleB z)‖^2) := by
    rw [density_zero hw hb]; simp only [A,LinearMap.comp_apply,active_sample]
  simp_rw [he,spin_sample,sampleB_sub]
  exact gaussian_test A F hM h (fun i => sampleB (r i))

theorem angular_lower_exp (hw : 0 < w) (hb : 0 < β) (α : ℝ) (Λ : Region) (x y : T) :
    exp (-(expo w β α * log (2+radius x y)/4)) ≤ Gα₀ w β α Λ x y := by
  let M := expo w β α * log (2+radius x y)
  let W := density Λ (quadratic w) β 0 0 0
  let f := fun z : Sample Λ => α * (omega x (fill Λ 0 z) - omega y (fill Λ 0 z))
  let d := exp (-(M/4))
  have hq := admissible_quadratic hw
  have hω := (Controlled.rotation (Λ := Λ) x).sub (Controlled.rotation y)
  have hi : Integrable (fun z => W z * cos (f z)) (reference Λ) := hω.cosine hq hb α
  have hw' : Integrable W (reference Λ) := integrable_density Λ 0 0 0 hq hb
  have hi' : Integrable (fun z => W z * (cos (f z) - d)) (reference Λ) := by
    simp_rw [mul_sub]; exact hi.sub (hw'.mul_const d)
  have hm : Measurable f := (measurable_const (a := α)).mul hω.meas
  have hh : 0 ≤ ∫ z, W z * (cos (f z) - d) ∂reference Λ := by
    refine positive_integral ((measurable_density Λ 0 0 0 (quadratic w) β).mul
      (hm.cos.sub measurable_const)) hi' ?_ ?_ (angular_kernel hw hb α x y)
    · intro m z; simp [W,f,gauge_density,omega,gauge_B]
    · intro z
      have hf' : f (-z) = -f z := by
        dsimp only [f]
        rw [spin_sample,spin_sample,show sampleB (-z) = -sampleB z from funext (B_inv z),map_neg]
      dsimp only [W]
      rw [hf',cos_neg,density_inv hq]
  simp_rw [mul_sub] at hh
  rw [integral_sub hi (hw'.mul_const d), integral_mul_const] at hh
  change d ≤ (∫ z, W z * cos (f z) ∂reference Λ) / mass Λ (quadratic w) β 0 0 0
  rw [le_div_iff₀ (mass_pos Λ 0 0 0 hq hb (vacuum_allowed hq)),mul_comm]
  exact sub_nonneg.mp hh

theorem pathLower : PathLower := by
  intro w β hw hb δ hd α ha
  refine ⟨1,expo w β α / 4,one_pos,div_pos (expo_pos hw hb _) (by norm_num),?_⟩
  intro Λ x y hxy
  rw [one_mul,Real.rpow_def_of_pos (by linarith [hxy.2.1] : 0 < 2 + radius x y)]
  apply le_trans _ (angular_lower_exp hw hb α Λ x y)
  exact le_of_eq (by congr 1; ring)

end Melting

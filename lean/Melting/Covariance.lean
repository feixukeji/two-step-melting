import Melting.TwoCopy

noncomputable section
open MeasureTheory Real Function
namespace Melting

set_option linter.unusedSectionVars false
variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] {μ : Measure G} [SFinite μ] {Γ : AddSubgroup G}

lemma covariance_of_factor (h : CellLaw μ Γ) (w f g R : G → ℝ)
    (hw : Integrable w μ) (hf : Integrable (fun x => w x * f x) μ)
    (hg : Integrable (fun x => w x * g x) μ)
    (hfg : Integrable (fun x => w x * f x * g x) μ)
    (hm : Measurable R) (hp : ∀ m ∈ Γ, ∀ x, R (m+m+x) = R x)
    (ht : ∀ m ∈ Γ, ∀ x y, R (m+x) * R (m+y) = R x * R y)
    (he : ∀ x y, R (x+y)*R (x-y) = w x * w y * (f x - f y) * (g x - g y)) :
    (∫ x, w x * f x ∂μ) * (∫ x, w x * g x ∂μ) ≤
      (∫ x, w x ∂μ) * ∫ x, w x * f x * g x ∂μ := by
  let a := fun x => w x * f x
  let b := fun x => w x * g x
  let d := fun x => w x * f x * g x
  let prod := fun (u v : G → ℝ) (z : G × G) => u z.1 * v z.2
  have eq : (uncurry fun x y => R (x+y) * R (x-y)) =
      (prod d w + prod w d) - (prod a b + prod b a) := by
    funext z
    simp only [uncurry,Pi.sub_apply,Pi.add_apply,prod,a,b,d,he]
    ring
  have hi₁ : Integrable (prod d w) (μ.prod μ) := hfg.mul_prod hw
  have hi₂ : Integrable (prod w d) (μ.prod μ) := hw.mul_prod hfg
  have hi₃ : Integrable (prod a b) (μ.prod μ) := hf.mul_prod hg
  have hi₄ : Integrable (prod b a) (μ.prod μ) := hg.mul_prod hf
  have hi : Integrable (uncurry fun x y => R (x+y) * R (x-y)) (μ.prod μ) := by
    rw [eq]; exact (hi₁.add hi₂).sub (hi₃.add hi₄)
  have hh := two_copy h R hm hp ht hi
  rw [integral_integral hi] at hh
  change 0 ≤ ∫ z, (uncurry fun x y => R (x+y)*R (x-y)) z ∂μ.prod μ at hh
  rw [eq,integral_sub' (hi₁.add hi₂) (hi₃.add hi₄),
    integral_add' hi₁ hi₂, integral_add' hi₃ hi₄] at hh
  unfold prod at hh
  simp_rw [integral_prod_mul] at hh
  dsimp [a,b,d] at hh
  linarith only [hh]

def gauss (q : G → ℝ) (x : G) := exp (-q x)
def wave (F : G →+ ℝ) (x : G) := cos (F x)
def halfSin (F : G →+ ℝ) (x : G) := sin (F x / 2)

structure QuadraticLaw (μ : Measure G) (Γ : AddSubgroup G) (q : G → ℝ) : Prop where
  meas : Measurable q
  par : ∀ x y, q (x+y) + q (x-y) = 2*q x + 2*q y
  gauge : ∀ m ∈ Γ, ∀ x, q (m+x) = q x
  integrable : Integrable (gauss q) μ

structure Character (Γ : AddSubgroup G) (F : G →+ ℝ) : Prop where
  meas : Measurable F
  period : ∀ m ∈ Γ, ∃ k : ℤ, F m = k * (2*π)

variable {q : G → ℝ} {F L : G →+ ℝ}

lemma Character.twice (h : Character Γ F) (m) (hm : m ∈ Γ) (x) :
    halfSin F (m+m+x) = halfSin F x := by
  obtain ⟨k,hk⟩ := h.period m hm
  unfold halfSin
  rw [map_add,map_add,hk,show ((k:ℝ)*(2*π)+k*(2*π)+F x)/2 = F x/2 + k*(2*π) by ring,
    sin_add_int_mul_two_pi]

lemma Character.pair (h : Character Γ F) (m) (hm : m ∈ Γ) (x y) :
    halfSin F (m+x) * halfSin F (m+y) = halfSin F x * halfSin F y := by
  obtain ⟨k,hk⟩ := h.period m hm
  have eq (x) : halfSin F (m+x) = (-1:ℝ)^k * halfSin F x := by
    unfold halfSin
    rw [map_add,hk,show ((k:ℝ)*(2*π)+F x)/2 = F x/2+k*π by ring,sin_add_int_mul_pi]
  rw [eq,eq,mul_mul_mul_comm,← pow_two,← zpow_natCast,← zpow_mul, mul_comm k,
    zpow_mul]
  norm_num

lemma Character.int_mul (h : Character Γ F) {w : G → ℝ} (hi : Integrable w μ) :
    Integrable (fun x => w x * wave F x) μ := by
  refine hi.norm.mono' (hi.aestronglyMeasurable.mul h.meas.cos.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul,Real.norm_eq_abs (wave F x)]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)

def halfWeight (q : G → ℝ) (x : G) := exp (-q x / 2)

lemma QuadraticLaw.product (hq : QuadraticLaw μ Γ q) (x y) :
    halfWeight q (x+y) * halfWeight q (x-y) = gauss q x * gauss q y := by
  unfold halfWeight gauss
  rw [← exp_add,← exp_add]
  congr 1; linarith only [hq.par x y]

lemma wave_sub (F : G →+ ℝ) (x y) :
    wave F x - wave F y = -2 * halfSin F (x+y) * halfSin F (x-y) := by
  rw [wave,wave,cos_sub_cos,halfSin,halfSin,map_add,map_sub]

theorem covariance_cos (h : CellLaw μ Γ) (hq : QuadraticLaw μ Γ q)
    (hf : Character Γ F) (hl : Character Γ L) :
    (∫ x, gauss q x * wave F x ∂μ) * (∫ x, gauss q x * wave L x ∂μ) ≤
      (∫ x, gauss q x ∂μ) * ∫ x, gauss q x * wave F x * wave L x ∂μ := by
  let R := fun x => 2 * halfWeight q x * halfSin F x * halfSin L x
  apply covariance_of_factor h _ _ _ R hq.integrable (hf.int_mul hq.integrable)
    (hl.int_mul hq.integrable) (hl.int_mul (hf.int_mul hq.integrable))
  · exact ((measurable_const.mul (hq.meas.neg.div_const 2).exp).mul
      (hf.meas.div_const 2).sin).mul (hl.meas.div_const 2).sin
  · intro m hm x
    simp only [R,hf.twice m hm,hl.twice m hm,halfWeight,hq.gauge _ (Γ.add_mem hm hm)]
  · intro m hm x y
    unfold R
    rw [mul_mul_mul_comm _ (halfSin L _),hl.pair m hm,
      mul_mul_mul_comm _ (halfSin F _),hf.pair m hm]
    simp only [halfWeight,hq.gauge m hm]
    ring
  · intro x y
    rw [wave_sub,wave_sub,← hq.product]
    unfold R; ring

theorem covariance_square (h : CellLaw μ Γ) (hq : QuadraticLaw μ Γ q)
    (hf : Character Γ F) (hl : Measurable L) (hz : ∀ m ∈ Γ, L m = 0)
    (hi : Integrable (fun x => gauss q x * (L x)^2) μ) :
    (∫ x, gauss q x ∂μ) * (∫ x, gauss q x * wave F x * (L x)^2 ∂μ) ≤
      (∫ x, gauss q x * wave F x ∂μ) * ∫ x, gauss q x * (L x)^2 ∂μ := by
  let R := fun x => 2 * halfWeight q x * halfSin F x * L x
  let g := fun x => -(2*(L x)^2)
  have hi' : Integrable (fun x => gauss q x * g x) μ := by
    convert hi.const_mul (-2) using 1
    funext x; dsimp [g]; ring
  have hfg : Integrable (fun x => gauss q x * wave F x * g x) μ := by
    convert hf.int_mul hi' using 1
    funext x; ring
  have hh := covariance_of_factor h _ _ _ R hq.integrable (hf.int_mul hq.integrable)
    hi' hfg (by
      exact ((measurable_const.mul (hq.meas.neg.div_const 2).exp).mul
        (hf.meas.div_const 2).sin).mul hl) (by
      intro m hm x
      simp only [R,hf.twice m hm,halfWeight,hq.gauge _ (Γ.add_mem hm hm),map_add,hz _ hm,
        zero_add]) (by
      intro m hm x y
      unfold R
      rw [mul_mul_mul_comm _ (L _),mul_mul_mul_comm _ (halfSin F _),hf.pair m hm]
      simp only [halfWeight,hq.gauge m hm,map_add,hz _ hm,zero_add]
      ring) (by
      intro x y
      rw [wave_sub,← hq.product]
      unfold R g; rw [map_add,map_sub]; ring)
  have hh' (u t : ℝ) : u * -(2*t^2) = -2 * (u*t^2) := by ring
  simp only [g,hh',integral_const_mul] at hh
  linarith only [hh]

end Melting

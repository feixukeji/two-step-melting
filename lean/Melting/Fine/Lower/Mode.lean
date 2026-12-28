import Melting.Fine.Lower.Symbol

/-! Estimates at one frequency. The two triangle curls are used separately
for the bounded errors and added before estimating the singular term. -/
noncomputable section
open Orientation Real
namespace Melting.Fine.Lower

def lead (w : ℝ) := √(2/w)
def loss (w : ℝ) := lead w * √(6*π^2) + 64*(2+lead w)

lemma lead_nonneg (w : ℝ) : 0 ≤ lead w := sqrt_nonneg _
lemma loss_nonneg (w : ℝ) : 0 ≤ loss w := by unfold loss lead; positivity

structure Mode where
  a₁ : ℂ
  a₂ : ℂ
  b₁ : ℂ
  b₂ : ℂ
  c₁ : ℂ
  c₂ : ℂ

namespace Mode
variable (z : Mode) (k : V) {w : ℝ}

def p := z.a₁
def q := z.b₁/2 + area*z.b₂
def s := -z.c₁/2 + area*z.c₂
def u := z.a₂
def v := -area*z.b₁ + z.b₂/2
def r := -area*z.c₁ - z.c₂/2
def up₁ := z.a₁+z.c₁-z.b₁
def up₂ := z.a₂+z.c₂-z.b₂
def down₁ := phase (-k.1)*z.b₁ - phase (-k.2)*z.a₁ - z.c₁
def down₂ := phase (-k.1)*z.b₂ - phase (-k.2)*z.a₂ - z.c₂

def elastic := ‖z.p‖^2 + ‖z.q‖^2 + ‖z.s‖^2
def curls := (‖z.up₁‖^2 + ‖z.up₂‖^2) + (‖z.down₁ k‖^2 + ‖z.down₂ k‖^2)
def energy (w : ℝ) := z.elastic / 2 + w*z.curls k
def scale (w : ℝ) := (2+lead w)*√(z.energy k w)

lemma elastic_nn : 0 ≤ z.elastic := by unfold elastic; positivity
lemma curls_nn : 0 ≤ z.curls k := by unfold curls; positivity
lemma energy_nn (hw : 0 < w) : 0 ≤ z.energy k w :=
  add_nonneg (div_nonneg z.elastic_nn (by norm_num)) (mul_nonneg hw.le (z.curls_nn k))
lemma scale_nn (w : ℝ) : 0 ≤ z.scale k w := by unfold scale lead; positivity

lemma curl_le (hw : 0 < w) :
    2 * z.curls k ≤ (lead w * √(z.energy k w))^2 := by
  rw [mul_pow,lead,sq_sqrt (by positivity),sq_sqrt (z.energy_nn k hw),energy]
  field_simp
  linarith only [z.elastic_nn]

lemma small (hw : 0 < w) :
    ‖z.p‖ ≤ z.scale k w ∧ ‖z.q‖ ≤ z.scale k w ∧ ‖z.s‖ ≤ z.scale k w ∧
    ‖z.up₁‖ ≤ z.scale k w ∧ ‖z.up₂‖ ≤ z.scale k w := by
  have h₁ : z.elastic ≤ z.scale k w ^ 2 := by
    have h : 2*√(z.energy k w) ≤ z.scale k w :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (lead_nonneg w)) (sqrt_nonneg _)
    apply le_trans _ (pow_le_pow_left₀ (by positivity) h 2)
    rw [mul_pow,sq_sqrt (z.energy_nn k hw),energy]
    linarith only [z.elastic_nn,mul_nonneg hw.le (z.curls_nn k)]
  have h₂ : 2*z.curls k ≤ z.scale k w ^ 2 := by
    apply (z.curl_le k hw).trans
    exact pow_le_pow_left₀ (mul_nonneg (lead_nonneg _) (sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (sqrt_nonneg _)) _
  unfold elastic at h₁
  unfold curls at h₂
  have h₃ := z.scale_nn k w
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply (sq_le_sq₀ (norm_nonneg _) h₃).mp <;>
    linarith [sq_nonneg ‖z.p‖,sq_nonneg ‖z.q‖,sq_nonneg ‖z.s‖,sq_nonneg ‖z.up₁‖,
      sq_nonneg ‖z.up₂‖,sq_nonneg ‖z.down₁ k‖,sq_nonneg ‖z.down₂ k‖]

lemma areaC : (area:ℂ)^2 = 3/4 := by
  have h := congrArg Complex.ofReal area_sq
  push_cast at h
  exact h

lemma angle_diff (hw : 0 < w) :
    ‖z.v-z.u‖ ≤ 8*z.scale k w ∧ ‖z.r-z.u‖ ≤ 8*z.scale k w := by
  have hv : (area:ℂ)*(z.v-z.u) = z.s-z.q/2-z.p/2+z.up₁/2-area*z.up₂ := by
    unfold v u s q p up₁ up₂
    linear_combination -z.b₁ * areaC
  have hr : (area:ℂ)*(z.r-z.u) = -z.q+z.s/2+z.p/2-z.up₁/2-area*z.up₂ := by
    unfold r u s q p up₁ up₂
    linear_combination -z.c₁ * areaC
  obtain ⟨hp,hq,hs,hx,hy⟩ := z.small k hw
  have ht : ‖(area:ℂ)*z.up₂‖ ≤ z.scale k w := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos area_pos]
    exact (mul_le_of_le_one_left (norm_nonneg _) area_le).trans hy
  have bound (t : ℂ) (h : ‖(area:ℂ)*t‖ ≤ 4*z.scale k w) : ‖t‖ ≤ 8*z.scale k w := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos area_pos] at h
    linarith only [h,mul_le_mul_of_nonneg_right area_ge (norm_nonneg t)]
  constructor
  · apply bound
    rw [hv]
    apply (norm_sub_le _ _).trans
    grw [norm_add_le,norm_sub_le,norm_sub_le]
    simp only [norm_div,Complex.norm_ofNat]; linarith [z.scale_nn k w]
  · apply bound
    rw [hr]
    apply (norm_sub_le _ _).trans
    grw [norm_sub_le,norm_add_le,norm_add_le]
    simp only [norm_neg,norm_div,Complex.norm_ofNat]; linarith [z.scale_nn k w]

lemma residual (hw : 0 < w) :
    ‖z.b₁+area*z.u‖ ≤ 10*z.scale k w ∧ ‖z.b₂-z.u/2‖ ≤ 10*z.scale k w := by
  have hx : z.b₁+area*z.u = z.q/2-area*(z.v-z.u) := by
    unfold q v; linear_combination -z.b₁ * areaC
  have hy : z.b₂-z.u/2 = area*z.q+(z.v-z.u)/2 := by
    unfold q v; linear_combination -z.b₂ * areaC
  have ht (t : ℂ) : ‖(area:ℂ)*t‖ ≤ ‖t‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos area_pos]
    exact mul_le_of_le_one_left (norm_nonneg _) area_le
  have h₁ := (z.small k hw).2.1
  have h₂ := (z.angle_diff k hw).1
  rw [hx,hy]
  constructor
  · apply (norm_sub_le _ _).trans
    rw [norm_div,Complex.norm_ofNat]; linarith [ht (z.v-z.u),z.scale_nn k w]
  · apply (norm_add_le _ _).trans
    rw [norm_div,Complex.norm_ofNat]; linarith [ht z.q,z.scale_nn k w]

lemma two_norm (x y : ℂ) : ‖x+y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2,sq_nonneg (‖x‖-‖y‖)]

lemma combined (hw : 0 < w) :
    ‖z.up₁+z.down₁ k‖^2 + ‖z.up₂+z.down₂ k‖^2 ≤ (lead w * √(z.energy k w))^2 := by
  apply le_trans _ (z.curl_le k hw)
  unfold curls
  linarith only [two_norm z.up₁ (z.down₁ k),two_norm z.up₂ (z.down₂ k)]

lemma diff_le :
    ‖diff k.1‖ ≤ 2*√(D k) ∧ ‖diff k.2‖ ≤ 2*√(D k) := by
  have hd : 0 ≤ D k := by unfold D; positivity
  constructor <;> apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <;>
    rw [mul_pow,sq_sqrt hd,D] <;>
    linarith only [sq_nonneg ‖diff k.1‖,sq_nonneg ‖diff k.2‖,sq_nonneg ‖diff (k.1-k.2)‖]

lemma error_bounds (hw : 0 < w) :
    ‖-(area:ℂ)*diff k.1*z.u‖ ≤ ‖z.up₁+z.down₁ k‖ + 24*√(D k)*z.scale k w ∧
    ‖(diff k.1/2-diff k.2)*z.u‖ ≤ ‖z.up₂+z.down₂ k‖ + 20*√(D k)*z.scale k w := by
  have h₁ : -(area:ℂ)*diff k.1*z.u = z.up₁+z.down₁ k +
      (diff k.2*z.p - diff k.1*(z.b₁+area*z.u)) := by
    unfold up₁ down₁ diff p; ring
  have h₂ : (diff k.1/2-diff k.2)*z.u = z.up₂+z.down₂ k -
      diff k.1*(z.b₂-z.u/2) := by unfold up₂ down₂ diff u; ring
  have hh := z.scale_nn k w
  obtain ⟨hp,hq⟩ := diff_le k
  obtain ⟨hx,hy⟩ := z.residual k hw
  rw [h₁,h₂]
  constructor
  · apply (norm_add_le _ _).trans
    apply add_le_add le_rfl
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul]
    linarith only [mul_le_mul hq (z.small k hw).1 (norm_nonneg _) (by positivity),
      mul_le_mul hp hx (norm_nonneg _) (by positivity),mul_nonneg (sqrt_nonneg (D k)) hh]
  · apply (norm_sub_le _ _).trans
    apply add_le_add le_rfl
    rw [norm_mul]
    linarith only [mul_le_mul hp hy (norm_nonneg _) (by positivity)]

lemma basic {a b c d t x y : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h₁ : a ≤ c+x) (h₂ : b ≤ d+y)
    (h : c^2+d^2 ≤ t^2) : a^2+b^2 ≤ (t+x+y)^2 := by
  have hc : c ≤ t := by nlinarith [sq_nonneg d]
  have hd : d ≤ t := by nlinarith [sq_nonneg c]
  linarith only [h,pow_le_pow_left₀ ha h₁ 2,pow_le_pow_left₀ hb h₂ 2,
    mul_le_mul_of_nonneg_right hc hx,mul_le_mul_of_nonneg_right hd hy,mul_nonneg hx hy]

lemma principal (hw : 0 < w) (hk : k ∈ bz) (h : 0 < Q k) :
    ‖z.u‖ ≤ (lead w / √(Q k) + lead w * √(6*π^2)) * √(z.energy k w) + 44*z.scale k w := by
  have hd := D_pos hk h
  have hs := z.scale_nn k w
  have ha := lead_nonneg w
  obtain ⟨hx,hy⟩ := z.error_bounds k hw
  have he := basic (by positivity) (by positivity) (by positivity) (norm_nonneg _) (norm_nonneg _)
    hx hy (z.combined k hw)
  rw [norm_mul,norm_mul _ z.u,mul_pow,mul_pow _ ‖z.u‖,← add_mul,D_identity] at he
  have ht : √(D k) * ‖z.u‖ ≤ lead w * √(z.energy k w) + 44*√(D k)*z.scale k w := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_sqrt hd.le]
    exact he.trans_eq (by congr 1; ring)
  have hr : ‖z.u‖ ≤ (1/√(D k)) * (lead w * √(z.energy k w)) + 44*z.scale k w := by
    field_simp
    linarith only [ht]
  apply hr.trans
  apply add_le_add _ le_rfl
  exact (mul_le_mul_of_nonneg_right (inv_D hk h) (by positivity :
    0 ≤ lead w * √(z.energy k w))).trans_eq (by ring)

def transverse (i : Fin 3) := if i = 0 then z.u else if i = 1 then z.v else z.r

theorem bound (hw : 0 < w) (hk : k ∈ bz) (h : 0 < Q k) (i : Fin 3) :
    ‖z.transverse i‖ ≤ (lead w / √(Q k) + loss w) * √(z.energy k w) := by
  have hl : ‖z.transverse i‖ ≤ ‖z.u‖ + 8*z.scale k w := by
    unfold transverse
    split_ifs
    · linarith [z.scale_nn k w]
    · linarith [(z.angle_diff k hw).1,norm_sub_norm_le z.v z.u]
    · linarith [(z.angle_diff k hw).2,norm_sub_norm_le z.r z.u]
  have hh := z.principal k hw hk h
  have hn := z.scale_nn k w
  unfold scale at *
  unfold loss
  linarith only [hl,hh,hn]

end Mode
end Melting.Fine.Lower

import Melting.Infinite.Moment

noncomputable section
open Orientation MeasureTheory Real Filter
namespace Melting.Infinite

variable {Λ : Region} {w E β : ℝ}

def stiffness (w E : ℝ) := min (1/2) (min w E)
def budget (w E β : ℝ) := 518400 / (β * stiffness w E)

lemma budget_pos (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) : 0 < budget w E β := by
  unfold budget stiffness
  positivity

lemma action_total (Λ : Region) (w E : ℝ) (X s) :
    stiffness w E * total Λ X s ≤ action Λ w E X s := by
  have h₁ : stiffness w E ≤ 1/2 := min_le_left _ _
  have h₂ : stiffness w E ≤ w := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : stiffness w E ≤ E := (min_le_right _ _).trans (min_le_right _ _)
  unfold total action
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add
    ((mul_le_mul_of_nonneg_right h₁ (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq
      (by ring))
    (mul_le_mul_of_nonneg_right h₂ (Finset.sum_nonneg fun _ _ => sq_nonneg' _)))
    (mul_le_mul_of_nonneg_right h₃ (Finset.sum_nonneg fun _ _ => sq_nonneg _))

lemma cost_total (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) (z : Plane Λ) :
    518400 * total Λ (fieldB Λ z) (fieldS Λ z) ≤
      budget w E β * ‖(√β • fullRows Λ w E) z‖ ^ 2 := by
  rw [LinearMap.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq_sqrt hb.le,
    full_norm hw hE,budget,div_mul_eq_mul_div]
  have hp : 0 < stiffness w E := by unfold stiffness; positivity
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left (action_total Λ w E (fieldB Λ z) (fieldS Λ z)) hb.le]

def stretch (e : Edge) (z : Config) := P (B z.1) e
def fluct (e : Edge) (z : Config) := dot (J (dir e)) (B z.1 e) - Ω z (tail e)
def grad (e : Edge) (z : Config) := g (B z.1) (fun e => z.2 e) e

lemma tail_ne (e : Edge) : tail e ≠ head e := by
  obtain ⟨x,i⟩ := e
  fin_cases i <;> simp [head,tail,show a ≠ b by decide,
    show a ≠ 0 by decide,show b ≠ 0 by decide]

lemma stable_stretch (e) : Stable (stretch e) := by
  intro n z
  rw [stretch,(real_gaugeN n z).1,lift_P]; rfl

lemma stable_fluct (e) : Stable (fluct e) := by
  intro n z
  have hh := lift_endpoint (fun x => (n x : ℝ)) (B z.1) (fun i => z.2 i)
    e (tail e) ((star_end _ _).mpr (.inl rfl))
  simp only [endpoint,tail_ne,↓reduceIte,add_zero] at hh
  rw [fluct,Ω_gaugeN,(real_gaugeN n z).1,hh,fluct]; ring

lemma stable_grad (e) : Stable (grad e) := by
  intro n z
  rw [grad,(real_gaugeN n z).1,(real_gaugeN n z).2,lift_g]; rfl

lemma cont_component (v : V) (e : Edge) :
    Continuous fun z : Config => dot v (B z.1 e) := by
  have h := (Orientation.Infinite.cont_B e).comp (continuous_fst (X := State) (Y := Edge → ℤ))
  exact (continuous_const.mul h.fst).add (continuous_const.mul h.snd)

lemma cont_grad (e) : Continuous (grad e) :=
  ((cont_Ω (head e)).sub (cont_Ω (tail e))).sub (continuous_const.mul (cont_s e))

def component (Λ : Region) (e : Edge) (v : V) : Plane Λ →ₗ[ℝ] ℝ where
  toFun x := dot v (fieldB Λ x e)
  map_add' _ _ := by simp [dot]; ring
  map_smul' _ _ := by simp [dot]; ring

def stepRow (Λ : Region) (e : Edge) : Plane Λ →ₗ[ℝ] ℝ where
  toFun x := g (fieldB Λ x) (fieldS Λ x) e
  map_add' x y := by
    change rotationRow Λ (head e) (x+y) - rotationRow Λ (tail e) (x+y) -
      √3 * fieldS Λ (x+y) e = (rotationRow Λ (head e) x - rotationRow Λ (tail e) x -
      √3 * fieldS Λ x e) + (rotationRow Λ (head e) y - rotationRow Λ (tail e) y -
      √3 * fieldS Λ y e)
    simp only [map_add,Pi.add_apply]; ring
  map_smul' c x := by
    change rotationRow Λ (head e) (c • x) - rotationRow Λ (tail e) (c • x) -
      √3 * fieldS Λ (c • x) e = c • (rotationRow Λ (head e) x - rotationRow Λ (tail e) x -
      √3 * fieldS Λ x e)
    simp; ring

lemma stretch_bound (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) (e) :
    RowBound w E β (budget w E β) (stretch e) := by
  intro Λ _
  refine ⟨component Λ e (dir e),fun t => ?_,fun z => ?_⟩
  · simp only [component,LinearMap.coe_mk,AddHom.coe_mk,coordinates_B]; rfl
  apply le_trans _ (cost_total hw hE hb z)
  change P (fieldB Λ z) e ^ 2 ≤ _
  have hp : P (fieldB Λ z) e ^ 2 ≤ ∑ i ∈ edges Λ, P (fieldB Λ z) i ^ 2 := by
    by_cases he : e ∈ edges Λ
    · exact Finset.single_le_sum (f := fun i => P (fieldB Λ z) i ^ 2) (fun _ _ => sq_nonneg _) he
    · have hz : P (fieldB Λ z) e = 0 := by simp [P,fieldB,he,dot]
      rw [hz,zero_pow (by decide : 2 ≠ 0)]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold total
  linarith only [hp,sq_nonneg (P (fieldB Λ z) e),
    Finset.sum_nonneg (s := faces Λ) (fun f _ => sq_nonneg' (localQ (fieldB Λ z) (fieldS Λ z) f)),
    Finset.sum_nonneg (s := faces Λ) (fun f _ => sq_nonneg (curl (fieldS Λ z) f))]

lemma fluct_bound (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) (e) :
    RowBound w E β (budget w E β) (fluct e) := by
  intro Λ _
  refine ⟨component Λ e (J (dir e)) - rotationRow Λ (tail e),fun t => ?_,fun z => ?_⟩
  · simp only [component,rotationRow,LinearMap.sub_apply,LinearMap.coe_mk,AddHom.coe_mk,
      coordinates_B,coordinates_S]; rfl
  apply le_trans _ (cost_total hw hE hb z)
  have hh := fluctuation_estimate (Λ := Λ) (X := fieldB Λ z) (s := fieldS Λ z)
    (fun i hi => by simp [fieldB,hi]) (fun i hi => by simp [fieldS,show i ∉ free Λ by simp [free,hi]])
    {e} tail (fun i => (star_end _ _).mpr (.inl rfl))
  simp only [Finset.sum_singleton,endpoint,tail_ne,↓reduceIte,add_zero] at hh
  set d := dot (J (dir e)) (fieldB Λ z e) - angle (fieldB Λ z) (fieldS Λ z) (tail e) with hd
  change d^2 ≤ _
  linarith only [hh,sq_nonneg d]

lemma grad_bound (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) (e) :
    RowBound w E β (budget w E β) (grad e) := by
  intro Λ _
  refine ⟨stepRow Λ e,fun t => ?_,fun z => ?_⟩
  · simp only [stepRow,LinearMap.coe_mk,AddHom.coe_mk,coordinates_B,coordinates_S]; rfl
  apply le_trans _ (cost_total hw hE hb z)
  have hh := gradient_estimate (Λ := Λ) (X := fieldB Λ z) (s := fieldS Λ z)
    (fun i hi => by simp [fieldB,hi]) (fun i hi => by simp [fieldS,show i ∉ free Λ by simp [free,hi]]) {e}
  rw [Finset.sum_singleton] at hh
  exact hh

def localSize (e : Edge) (z : Config) := stretch e z ^ 2 + fluct e z ^ 2 + grad e z ^ 2

lemma local_nn (e z) : 0 ≤ localSize e z := by unfold localSize; positivity

theorem local_moment (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) (e : Edge) (n : ℕ) :
    Integrable (localSize e) (avg w E β n) ∧
      (∫ z, localSize e z ∂avg w E β n) ≤ 2 * budget w E β := by
  have hc := (budget_pos hw hE hb).le
  obtain ⟨ia,ha⟩ := avg_moment hw hE hb (F := stretch e) (cont_component _ e).measurable
    (stable_stretch e) hc (stretch_bound hw hE hb e) n
  have hf : Continuous (fluct e) := (cont_component _ e).sub (cont_Ω (tail e))
  obtain ⟨ib,hb'⟩ := avg_moment hw hE hb hf.measurable
    (stable_fluct e) hc (fluct_bound hw hE hb e) n
  obtain ⟨ic,hc'⟩ := avg_moment hw hE hb (cont_grad e).measurable
    (stable_grad e) hc (grad_bound hw hE hb e) n
  refine ⟨(ia.add ib).add ic,?_⟩
  unfold localSize
  have iab : Integrable (fun z => stretch e z ^ 2 + fluct e z ^ 2) (avg w E β n) := ia.add ib
  rw [integral_add iab ic,integral_add ia ib]
  linarith

end Melting.Infinite

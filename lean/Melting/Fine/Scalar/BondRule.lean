import Melting.Fine.Scalar.Anchor

/-! A local function of energy coordinates for each connected set. -/
noncomputable section
open Orientation Real Finset Metric
open Melting.Fine.Upper (SetE Connected parts part_mem)
open scoped Classical
namespace Melting.Fine.Scalar.Gas

variable {w β r L : ℝ} {n : ℕ} {A : SetE}

abbrev Row (A : SetE) := ↥A → V
def scale (A : SetE) : Row A →ₗ[ℝ] (Edge → V) where
  toFun X e := if h : e ∈ A then (3:ℝ)⁻¹ • X ⟨e,h⟩ else 0
  map_add' _ _ := by funext e; by_cases h : e ∈ A <;> simp [h,smul_add]
  map_smul' c _ := by funext e; by_cases h : e ∈ A <;> simp [h,smul_comm _ c]

lemma scale_bound {Y : Row A} (hy : ‖Y‖ ≤ 3) (e) (he : e ∈ A) :
    ‖scale A Y e‖ ≤ 1 := by
  simp only [scale,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left he,norm_smul]
  norm_num
  linarith only [(norm_le_pi_norm Y ⟨e,he⟩).trans hy]

def amount (L : ℝ) (d : ℕ) := (2:ℝ)^d*d/L^d
def rule (Λ : Region) (r : ℝ) (A : SetE) : Analytic.Rule (Row A) :=
  fun X Y => coefficient (W Λ r (scale A X) (scale A Y)) A

lemma tube (h : Thin r L) (Λ : Region) (A : SetE) :
    Analytic.Tube (rule Λ r A) 3 (amount L A.card) := by
  have hp := one_pos.trans h.big
  refine ⟨by unfold amount; positivity,fun X Y hy =>
    (W_sparse h Λ _ _ (scale_bound hy)).coeff_bound h.big,?_⟩
  intro v x y hv hy
  have hs (x : Row A) (s : ℝ) : scale A (x+s • v) = along (scale A x) (scale A v) s := by
    rw [map_add,map_smul]; rfl
  unfold Analytic.line rule
  simp only [hs]
  apply coeff_holomorphic h _ _ _ _ isOpen_ball
  intro z hz
  rw [← hs]
  exact scale_bound (Analytic.imag_le hv hy hz)

def extract (hw : 0 < w) (hb : 0 < β) (n : ℕ) (A : SetE) : Output n →ₗ[ℝ] Row A :=
  if Connected A then
    (3:ℝ) • LinearMap.pi (fun e : ↥A => (restore hw hb (anchor n A) e).comp (fill n))
  else 0

lemma extract_apply (hw : 0 < w) (hb : 0 < β) (hc : Connected A) (v : Output n) (e : Edge)
    (he : e ∈ A) :
    scale A (extract hw hb n A v) e = recovered hw hb n A v e := by
  simp [scale,he,extract,hc,recovered]

def factor (w β : ℝ) := 50000*(1+costScale w β)
lemma factor_le (w β : ℝ) : 1 ≤ factor w β := by
  unfold factor; linarith [costScale_nn w β]

lemma card_plus_three (d : ℕ) : (d:ℝ)+3 ≤ 3*(2:ℝ)^d := by
  have hh : (d:ℝ)+1 ≤ (2:ℝ)^d := by exact_mod_cast Nat.lt_two_pow_self (n := d)
  linarith [Nat.cast_nonneg (α := ℝ) d]

lemma extract_bound (hw : 0 < w) (hb : 0 < β) (n : ℕ) (A : SetE) (v : Output n) :
    ‖extract hw hb n A v‖ ≤ factor w β * 2^A.card * loc (neighborhood n A) v := by
  have hy := loc_nn (neighborhood n A) v
  have hp := costScale_nn w β
  have hf := zero_le_one.trans (factor_le w β)
  by_cases hc : Connected A
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro e
    simp only [extract,ite_eq_left hc,LinearMap.smul_apply,Pi.smul_apply,
      LinearMap.pi_apply,LinearMap.comp_apply,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    apply (mul_le_mul_of_nonneg_left (recover_bound hw hb hc v e e.prop)
      (by norm_num : (0:ℝ) ≤ 3)).trans
    grw [card_plus_three]
    unfold factor
    linarith only [mul_nonneg (mul_nonneg hp (by positivity : 0 ≤ (2:ℝ)^A.card)) hy,
      mul_nonneg (by positivity : 0 ≤ (2:ℝ)^A.card) hy]
  simp only [extract,ite_eq_right hc,LinearMap.zero_apply,norm_zero]
  positivity

def localRule (hw : 0 < w) (hb : 0 < β) (h : Thin r L) (n : ℕ) (A : SetE) :=
  LocalRule.ofTube (tube h (domain n) A) (neighborhood n A) (extract hw hb n A)
    (one_le_mul_of_one_le_of_one_le (factor_le w β) (one_le_pow₀ (by norm_num)))
    (extract_bound hw hb n A)

def weight (w β L : ℝ) (d : ℕ) := 1024*amount L d*(factor w β*2^d)^3
lemma rule_weight (hw : 0 < w) (hb : 0 < β) (h : Thin r L) (n : ℕ) (A : SetE) :
    (localRule hw hb h n A).weight = weight w β L A.card := rfl

lemma rule_val (hw : 0 < w) (hb : 0 < β) (h : Thin r L) (n : ℕ) (A : SetE)
    (v : Output n) :
    (localRule hw hb h n A).val v =
      realCoeff (domain n) r A (scale A (extract hw hb n A v)) := by
  change (coefficient (W _ _ _ (scale A 0)) A).re = _
  rw [map_zero]; rfl

theorem potential_eval (p : Parameters w β r) (h : Thin r L) (n : ℕ) (v : Bonds n) :
    exp ((LocalRule.jet (parts (edges (domain n))) (localRule p.hw p.hb h n)).val
      ((p.A n).K v)) = waves (coeffs _ r) (freq _) v := by
  simp only [LocalRule.jet,rule_val]
  apply match_potential h p.hw p.hb p.hc
  intro A ha
  obtain ⟨z,hz⟩ := recover_gradient p.hw p.hb (part_mem.mp ha).2 v
  refine ⟨z,fun e he => ?_⟩
  rw [extract_apply _ _ (part_mem.mp ha).2 _ e he]
  exact hz e he

end Melting.Fine.Scalar.Gas

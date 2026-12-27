import Melting.Upper.LiftMoment
import Melting.Upper.Decorations

/-! The lift sum of a marked component. Each column touches at most two
marked rows, so no moment higher than the fourth is used. -/
noncomputable section
open Orientation Real MeasureTheory Finset
namespace Melting.Upper

variable {E F : Type} [Fintype E] [Fintype F]

def rowMajorant (c : F → E → ℝ) (r : E → ℝ) (f : F) :=
  ∏ e, if c f e ≠ 0 then 1+r e else 1

omit [Fintype F] in
lemma row_bound {c : F → E → ℝ} {r : E → ℝ} (h : ∀ e, 0 ≤ r e)
    {f : F} (hc : ∑ e, |c f e| ≤ 3) :
    1 + (∑ e, |c f e| * r e)^2 ≤ 10 * (rowMajorant c r f)^2 := by
  classical
  let p : E → ℝ := fun e => if c f e ≠ 0 then 1+r e else 1
  have hp (e : E) : 1 ≤ p e := by unfold p; split <;> linarith [h e]
  have h1 : 1 ≤ rowMajorant c r f := one_le_prod₀ fun i _ => hp i
  have hb : (∑ e, |c f e| * r e) ≤ 3 * rowMajorant c r f := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ rowMajorant c r f))
    rw [sum_mul]
    apply sum_le_sum
    intro e _
    by_cases he : c f e = 0
    · simp [he]
    have hh : p e ≤ rowMajorant c r f := by
      have hm := prod_le_prod_of_subset_of_one_le₀ (f := p) (singleton_subset_iff.mpr (mem_univ e))
        (fun i _ => zero_le_one.trans (hp i)) (fun i _ _ => hp i)
      rw [prod_singleton] at hm
      exact hm
    rw [show p e = 1+r e from ite_eq_left he] at hh
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h0 := sum_nonneg (s := univ) (fun i _ => mul_nonneg (abs_nonneg (c f i)) (h i))
  nlinarith [pow_le_pow_left₀ h0 hb 2]

lemma column_bound {c : F → E → ℝ} {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    (hc : ∀ e, (univ.filter fun f => c f e ≠ 0).card ≤ 2) :
    (∏ f, (rowMajorant c r f)^2) ≤ ∏ e, (1+r e)^4 := by
  unfold rowMajorant
  simp_rw [← prod_pow]
  rw [prod_comm]
  apply prod_le_prod₀ (fun i _ => prod_nonneg fun _ _ => sq_nonneg _)
  intro e _
  rw [prod_pow,← prod_filter,prod_const,← pow_mul]
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (hr e)) (by have := hc e; omega)

variable {κ K : ℝ} (hk : 1 ≤ κ) (hu : κ ≤ K) {n : ℕ} {t C : ℝ}

def LL (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (C : ℝ) :=
  ∀ b q, ‖imaginary q‖ ≤ 3 →
    ‖globalError hk hu n b q‖ ≤ C/n * (1+‖vec b - realPart q‖^2)

def covered (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (t : ℝ) (w : E → CV)
    (b : (E → T) → F → T) (q : F → CV) (i : E → T) :=
  (∏ e, kernel t (w e) (i e)) * ∏ f, globalError hk hu n (b i f) (q f)

theorem covered_majorant (hc : 0 < C) (hl : LL hk hu n C) (t : ℝ)
    (c : F → E → ℝ) (hrow : ∀ f, ∑ e, |c f e| ≤ 3)
    (hcol : ∀ e, (univ.filter fun f => c f e ≠ 0).card ≤ 2)
    (w : E → CV) (b : (E → T) → F → T) (q : F → CV)
    (hq : ∀ f, ‖imaginary (q f)‖ ≤ 3) (i : E → T)
    (hb : ∀ f, ‖vec (b i f) - realPart (q f)‖ ≤ ∑ e, |c f e| * ‖vec (i e) + realPart (w e)‖) :
    ‖covered hk hu n t w b q i‖ ≤
      (10*C/n)^Fintype.card F * ∏ e, edgeMajorant t (w e) (i e) := by
  let r := fun e => ‖vec (i e) + realPart (w e)‖
  have hr : ∀ e, 0 ≤ r e := fun _ => norm_nonneg _
  have hf (f) : ‖globalError hk hu n (b i f) (q f)‖ ≤
      10*C/n * rowMajorant c r f ^ 2 := by
    apply (hl _ _ (hq f)).trans
    have hh := (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (hb f) 2) 1).trans
      (row_bound hr (hrow f))
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ C/n)).trans
    exact le_of_eq (by ring)
  have h := prod_le_prod₀ (s := univ) (fun _ _ => norm_nonneg _) (fun f _ => hf f)
  rw [prod_mul_distrib,prod_const,card_univ] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (column_bound hr hcol) (by positivity))
  rw [covered,norm_mul,norm_prod,norm_prod]
  simp only [edgeMajorant,prod_mul_distrib]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h' (prod_nonneg fun _ _ => norm_nonneg _)

theorem covered_estimate (ht : 0 < t) (hc : 0 < C) (hl : LL hk hu n C)
    (hn : 10*C/n * edgeConst t ^ 3 ≤ activity^3)
    (c : F → E → ℝ) (hrow : ∀ f, ∑ e, |c f e| ≤ 3)
    (hcol : ∀ e, (univ.filter fun f => c f e ≠ 0).card ≤ 2)
    (hcard : Fintype.card E ≤ 3 * Fintype.card F)
    (w : E → CV) (hw : ∀ e, ‖imaginary (w e)‖ ≤ 1)
    (b : (E → T) → F → T) (q : F → CV) (hq : ∀ f, ‖imaginary (q f)‖ ≤ 3)
    (hb : ∀ i f, ‖vec (b i f) - realPart (q f)‖ ≤ ∑ e, |c f e| * ‖vec (i e) + realPart (w e)‖) :
    Integrable (covered hk hu n t w b q) Measure.count ∧
    ‖∫ i, covered hk hu n t w b q i ∂Measure.count‖ ≤ (activity^3)^Fintype.card F := by
  obtain ⟨hi,hb'⟩ := product_majorant ht w hw
  have hd := Filter.Eventually.of_forall (f := MeasureTheory.ae Measure.count)
    fun i => covered_majorant hk hu hc hl t c hrow hcol w b q hq i (hb i)
  have hi' := hi.const_mul ((10*C/n)^Fintype.card F)
  refine ⟨hi'.mono' (measurable_of_countable _).aestronglyMeasurable hd,?_⟩
  apply (norm_integral_le_of_norm_le hi' hd).trans
  rw [integral_const_mul]
  have he := hb'.trans (pow_le_pow_right₀ (edgeConst_one t) hcard)
  rw [pow_mul] at he
  apply (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ (10*C/n)^Fintype.card F)).trans
  rw [← mul_pow]
  have h0 : 0 ≤ edgeConst t := zero_le_one.trans (edgeConst_one t)
  exact pow_le_pow_left₀ (by positivity) hn _

end Melting.Upper

import Melting.Upper.Newton
import Melting.Upper.FixedPoint

/-! A uniform analytic inverse for the centered exponential family. -/
noncomputable section
open Orientation Real
namespace Melting.Upper

def newtonRadius (m D : ℝ) := min 1 (m / (16 * momentBound D))
def targetRadius (m D : ℝ) := min 1 (newtonRadius m D * m / 16)

lemma newton_pos {m : ℝ} (hm : 0 < m) (D : ℝ) : 0 < newtonRadius m D := by
  have h : 0 < momentBound D := massBound_pos _
  unfold newtonRadius
  positivity

lemma target_pos {m : ℝ} (hm : 0 < m) (D : ℝ) : 0 < targetRadius m D := by
  have h := newton_pos hm D
  unfold targetRadius
  positivity

variable {p : T → ℝ} {z : T} {m D : ℝ} {u d : CV}

namespace Envelope

def step (H : Envelope p z m D) (d u : CV) := H.equiv.symm (d - remainder p d u)

lemma contraction (H : Envelope p z m D) (hd : ‖d‖ ≤ targetRadius m D) :
    Contracts (newtonRadius m D) (H.step d) := by
  have hm := H.pos
  have hM : 0 < momentBound D := massBound_pos _
  have h1 : ‖d‖ ≤ 1 := hd.trans (min_le_left _ _)
  have h2 : ‖d‖ ≤ newtonRadius m D * m / 16 := hd.trans (min_le_right _ _)
  refine ⟨(newton_pos hm D).le,?_,?_⟩
  · rw [step,remainder_zero,sub_zero]
    apply (H.inverse_bound d).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ hm]
    linarith
  · intro x y hx hy
    rw [step,step,← map_sub,sub_sub_sub_cancel_left]
    apply (H.inverse_bound _).trans
    have hb := H.remainder_lipschitz h1 (min_le_left _ _) hy hx
    rw [norm_sub_rev x y]
    apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 8/m)).trans
    have h3 : newtonRadius m D ≤ m/(16*momentBound D) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    unfold newtonRadius at h3
    rw [div_mul_eq_mul_div,div_le_iff₀ hm]
    linarith only [mul_le_mul_of_nonneg_right h3 (norm_nonneg (y-x))]

def solve (H : Envelope p z m D) (d : CV) : CV := by
  classical
  exact if hd : ‖d‖ ≤ targetRadius m D then
    (H.contraction hd).exists_solution.choose else (0:CV)

lemma solution (H : Envelope p z m D) (hd : ‖d‖ ≤ targetRadius m D) :
    ‖H.solve d‖ ≤ newtonRadius m D ∧ H.step d (H.solve d) = H.solve d := by
  rw [solve,dite_eq_left hd]
  exact (H.contraction hd).exists_solution.choose_spec

lemma solve_bound (H : Envelope p z m D) (hd : ‖d‖ ≤ targetRadius m D) :
    ‖H.solve d‖ ≤ (16/m) * ‖d‖ := by
  have h := (H.contraction hd).bound (H.solution hd).1 (H.solution hd).2
  rw [step,remainder_zero,sub_zero] at h
  apply (h.trans (mul_le_mul_of_nonneg_left (H.inverse_bound d) (by norm_num))).trans
  exact le_of_eq (by ring)

lemma solve_holo (H : Envelope p z m D) {s : Set ℂ} (hs : IsOpen s)
    {a : ℂ → CV} (ha : DifferentiableOn ℂ a s) (hd : ∀ t ∈ s, ‖a t‖ ≤ targetRadius m D) :
    DifferentiableOn ℂ (fun t => H.solve (a t)) s := by
  refine Contracts.holomorphic (F := fun t => H.step (a t)) hs
    (fun t h => H.contraction (hd t h)) ?_ (fun t h => H.solution (hd t h))
  intro v hv hv'
  have hr := H.remainder_holo hs ha hv
    (fun t h => (hd t h).trans (min_le_left _ _))
    (fun t h => (hv' t h).trans (min_le_left _ _))
  exact H.equiv.symm.differentiable.comp_differentiableOn (ha.sub hr)

lemma solved_iff (H : Envelope p z m D) (d u : CV) :
    H.step d u = u ↔ jac p u + remainder p d u = d := by
  rw [step,H.equiv.symm_apply_eq]
  change d - remainder p d u = jac p u ↔ _
  exact ⟨fun h => (sub_eq_iff_eq_add.mp h).symm,fun h => sub_eq_iff_eq_add.mpr h.symm⟩

lemma centered_lift (H : Envelope p z m D) :
    HasSum (fun i => (p i:ℂ) • liftR (disp (bary p) i)) 0 := by
  have hx := Complex.hasSum_ofReal.mpr (H.centered.mean (1,0))
  have hy := Complex.hasSum_ofReal.mpr (H.centered.mean (0,1))
  simpa [dot,liftR,Prod.smul_mk,Prod.mk_zero_zero] using hx.prodMk hy

/-- The unnormalized form of the exact complex saddle equation. -/
lemma saddle_sum (H : Envelope p z m D) (hd : ‖d‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    HasSum (fun i => mgfTerm p u i • (liftR (disp (bary p) i) - d))
      (jac p u + remainder p d u - d) := by
  have h := (((H.jac_sum u).add (H.remainder_sum hd hu)).sub
    ((Complex.hasSum_ofReal.mpr H.total).smul_const d)).add
      (H.centered_lift.sub ((H.pair_mean u).smul_const d))
  simp only [Complex.ofReal_one,one_smul,zero_smul,sub_zero,add_zero] at h
  refine h.congr_fun fun i => ?_
  ext <;> simp [mgfTerm,remainderTerm,jacTerm,tailExp] <;> ring

theorem saddle (H : Envelope p z m D) (hd : ‖d‖ ≤ targetRadius m D) :
    HasSum (fun i => mgfTerm p (H.solve d) i • (liftR (disp (bary p) i) - d)) 0 := by
  have h := H.saddle_sum (hd.trans (min_le_left _ _))
    ((H.solution hd).1.trans (min_le_left _ _))
  rwa [(H.solved_iff _ _).mp (H.solution hd).2,sub_self] at h

end Envelope
end Melting.Upper

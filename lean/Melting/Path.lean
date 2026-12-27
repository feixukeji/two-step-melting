import Melting.Green
import Orientation.Split
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section
open Orientation Real
open scoped RealInnerProductSpace
namespace Melting

def closedEdges : Submodule ℝ StressSpace where
  carrier := {z | ∀ f, curl z f = 0}
  add_mem' := by
    intro x y hx hy f
    change curl (x+y : StressSpace) f = 0
    have h : curl (x+y : StressSpace) f = curl x f + curl y f := by
      simp only [curl,lp.coeFn_add,Pi.add_apply]; split <;> ring
    rw [h,hx f,hy f,zero_add]
  zero_mem' := by intro f; simp [curl]
  smul_mem' := by
    intro t x hx f
    have h : curl (t • x : StressSpace) f = t * curl x f := by
      simp only [curl,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]; split <;> ring
    rw [h,hx f,mul_zero]

lemma closed_edges : IsClosed (closedEdges : Set StressSpace) := by
  have h (e : Edge) : Continuous (fun z : StressSpace => (z e : ℝ)) :=
    (lp.evalCLM ℝ (fun _ : Edge => ℝ) 2 e).continuous
  change IsClosed {z : StressSpace | ∀ f, curl z f = 0}
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro f
  apply isClosed_eq _ continuous_const
  unfold curl
  split
  · exact ((h (f.1,0)).add (h (f.1,2))).sub (h (f.1,1))
  · exact ((h (f.1+a,1)).sub (h (f.1+b,0))).sub (h (f.1,2))

instance : CompleteSpace closedEdges := closed_edges.completeSpace_coe

def routeVector (l : Edge →₀ ℤ) := trunc l.support (fun e => l e)
def projection (l : Edge →₀ ℤ) := closedEdges.starProjection (routeVector l)

lemma route_apply (l : Edge →₀ ℤ) (e : Edge) : routeVector l e = l e := by
  simp only [routeVector,trunc,lp.coeFn_sum,lp.coeFn_single,Finset.sum_apply,Finset.sum_pi_single]
  split
  · rfl
  next h => simp [Finsupp.notMem_support_iff.mp h]

lemma projected_pair {x y : T} {l : Edge →₀ ℤ} (hl : Routes x y l) (z : StressSpace)
    (u : T → ℝ) (hz : ∀ e, z e = u (head e) - u (tail e)) :
    ⟪projection l,z⟫ = u x - u y := by
  have hc : z ∈ closedEdges := by
    rintro ⟨x,k⟩
    cases k <;> simp [curl,hz,head,tail,add_right_comm x a b] <;> ring
  have h := closedEdges.starProjection_inner_eq_zero (routeVector l) z hc
  rw [inner_sub_left,sub_eq_zero] at h
  rw [projection,← h,routeVector,trunc,sum_inner,← hl u]
  apply Finset.sum_congr rfl
  intro e _
  rw [lp.inner_single_left,Real.inner_apply,hz]

lemma partial_sq (z : StressSpace) (D : Finset Edge) :
    ∑ e ∈ D, z e ^ 2 ≤ ‖z‖^2 := by
  have h := (lp.hasSum_inner (𝕜 := ℝ) z z)
  rw [real_inner_self_eq_norm_sq] at h
  exact sum_le_hasSum D (fun e _ => sq_nonneg (z e))
    (by simpa [Real.inner_apply,pow_two] using h : HasSum (fun e => z e ^ 2) (‖z‖^2))

/-- Projection in the full plane. The fan estimate applies to all square-summable
gradients, even when the potential is unbounded. -/
theorem projection_bound {x y : T} {l : Edge →₀ ℤ} (hl : Routes x y l) :
    ‖projection l‖ ^ 2 ≤ 128 * log (2 + radius x y) := by
  have hz : projection l ∈ closedEdges := closedEdges.starProjection_apply_mem _
  obtain ⟨u,_,hu⟩ := closed_potential (projection l) hz
  have h := projected_pair hl (projection l) u hu
  rw [real_inner_self_eq_norm_sq] at h
  have hp := Fan.green u (‖projection l‖ ^ 2) (fun S => by
    simp only [bondCost,← hu]; exact partial_sq _ _) x y
  rw [← h] at hp
  by_cases hn : ‖projection l‖ = 0
  · rw [hn,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by norm_num) (log_nonneg (by linarith [show 0 ≤ radius x y from sqrt_nonneg _]))
  exact le_of_mul_le_mul_right (by rwa [← pow_two]) (sq_pos_of_ne_zero hn)

def dualScalar (ψ : Face → ℝ) (e : Edge) := ψ (leftFace e) - ψ (rightFace e)

theorem projection_dual (l : Edge →₀ ℤ) :
    ∃ ψ, ∀ e, (l e : ℝ) - projection l e = dualScalar ψ e := by
  let r := routeVector l - projection l
  let H : Edge → V := fun e => (r e,0)
  have hbal (x) : divAt H x = 0 := by
    let d₁ (e : Edge) := (d (bump x (1,0)) e).1
    let z := trunc (starEdges x) d₁
    have hz (e) : z e = d₁ e := by
      simp only [z,trunc,lp.coeFn_sum,lp.coeFn_single,Finset.sum_apply,Finset.sum_pi_single]
      split
      · rfl
      next h => simp [d₁,bump_support x _ e h]
    have hc : z ∈ closedEdges := by
      intro f
      have h := congrArg Prod.fst (curl_d (bump x (1,0)) f)
      simp only [curl,hz,d₁] at h ⊢
      split <;> split at h <;> first | exact h | contradiction
    have ho : ⟪r,z⟫ = 0 := closedEdges.starProjection_inner_eq_zero _ z hc
    unfold z trunc at ho
    rw [inner_sum] at ho
    simp only [lp.inner_single_right,Real.inner_apply] at ho
    have h₁ := divergence H x (1,0)
    simp only [dot,H,zero_mul,mul_zero,add_zero,mul_one] at h₁
    apply Prod.ext
    · exact h₁.symm.trans ho
    · simp [divAt,H]
  obtain ⟨h,he⟩ := dual_potential H hbal
  refine ⟨fun f => (h f).1,?_⟩
  intro e
  have hv : (dual h e).1 = (l e : ℝ) - projection l e := by
    rw [he]; simp [H,r,route_apply]
  rw [← hv]
  obtain ⟨x,i⟩ := e
  fin_cases i <;> simp [dualScalar,dual,leftFace,rightFace]

end Melting

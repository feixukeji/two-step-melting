import Orientation.Potential
import Orientation.Stokes
import Mathlib.Tactic.LinearCombination

/-! Direct Korn inequality. The sum of oriented areas of a finite distortion
gradient vanishes. On each triangle the remaining error is a trace square. -/
noncomputable section
open Function Real
namespace Orientation

def det₂ (x y : V) := x.1 * y.2 - x.2 * y.1
def excess (X : Edge → V) (e : Edge) := sq (X e) - 4 * P X e ^ 2

lemma triangle_korn (r s : V) :
    (sq r - 4 * dot (1,0) r ^ 2) +
    (sq s - 4 * dot (1/2,√3/2) s ^ 2) +
    (sq (s-r) - 4 * dot (-1/2,√3/2) (s-r) ^ 2) =
    2 * √3 * det₂ r s - (√3 * r.1 + 2*s.2 - r.2)^2 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  simp only [sq,dot,det₂,Prod.fst_sub,Prod.snd_sub]
  generalize (√3:ℝ) = z at *
  linear_combination (r.1^2 - s.2^2 - (s.2-r.2)^2) * h

lemma triangle_excess (X : Edge → V) (x y z : T)
    (ht : X (z,2) = X (y,1) - X (x,0)) :
    excess X (x,0) + excess X (y,1) + excess X (z,2) ≤
      2 * √3 * det₂ (X (x,0)) (X (y,1)) := by
  simp only [excess,P,dir₀,dir₁,dir₂,ht]
  rw [triangle_korn]
  exact sub_le_self _ (sq_nonneg _)

def area (v : T → V) (e : Edge) := 2 * √3 * det₂ (v (tail e)) (d v e)

lemma local_korn (v : T → V) (f : Face) :
    incidence (excess (d v)) (-excess (d v)) f ≤ curl (area v) f := by
  obtain ⟨x,c⟩ := f
  cases c
  · have h := triangle_excess (d v) (x+b) (x+a) x (by
      simp [d,tail,head,add_right_comm x a b])
    simp only [incidence,Bool.false_eq_true,↓reduceIte,Pi.neg_apply,sub_neg_eq_add]
    rw [add_comm (excess _ (x+a,1))]
    apply h.trans_eq
    simp [curl,area,d,det₂,tail,head,add_right_comm x a b]
    ring
  · have h := triangle_excess (d v) x x x (by simp [d,tail,head])
    simp only [incidence,↓reduceIte,Pi.neg_apply,sub_neg_eq_add]
    rw [add_right_comm]
    apply h.trans_eq
    simp [curl,area,d,det₂,tail,head]
    ring

theorem korn {X : Edge → V} (hx : HasFiniteSupport X) (hc : ∀ f, curl X f = 0) :
    ∑ᶠ e, sq (X e) ≤ 4 * ∑ᶠ e, P X e ^ 2 := by
  obtain ⟨v,_,hv⟩ := closed_potential X hc
  have he : X = d v := funext hv
  subst X
  have hq : HasFiniteSupport (fun e => sq (d v e)) := hx.comp sq_zero
  have hp : HasFiniteSupport (fun e => 4 * P (d v) e ^ 2) := by
    apply Set.Finite.subset hx
    intro e h
    exact fun hz => h (by simp [P,dot,hz])
  have ha : HasFiniteSupport (area v) := by
    apply Set.Finite.subset hx
    intro e h
    exact fun hz => h (by simp [area,det₂,hz])
  have hL : HasFiniteSupport (excess (d v)) := hq.sub hp
  have hR : HasFiniteSupport (-excess (d v)) := hL.neg
  have h := finsum_le_finsum (finite_incidence hL hR) (finite_incidence ha ha) (local_korn v)
  rw [sum_incidence hL hR, sum_incidence ha ha] at h
  simp only [Pi.neg_apply, sub_neg_eq_add,sub_self,finsum_zero,
    finsum_add_distrib hL hL] at h
  unfold excess at h
  rw [finsum_sub_distrib hq hp, ← mul_finsum] at h
  linarith

theorem korn_finset (D : Finset Edge) (X : Edge → V) (hd : ∀ e, e ∉ D → X e = 0)
    (hc : ∀ f, curl X f = 0) :
    ∑ e ∈ D, sq (X e) ≤ 4 * ∑ e ∈ D, P X e ^ 2 := by
  have hx : HasFiniteSupport X := D.finite_toSet.subset fun e he =>
    by_contra fun hn => he (hd e hn)
  have h := korn hx hc
  rw [finsum_eq_sum_of_support_subset _ (s := D),
    finsum_eq_sum_of_support_subset (s := D) (fun e => P X e ^ 2)] at h
  · exact h
  · intro e he
    by_contra hn
    exact he (by simp [P,dot,hd e hn])
  · intro e he
    by_contra hn
    exact he (by simp [hd e hn])

end Orientation

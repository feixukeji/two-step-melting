import Melting.RealBonds

noncomputable section
open Orientation Real Finset
namespace Melting.Hot

variable {Λ : Region} {K : ℝ}

lemma gamma_norm (u : V) :
    Orientation.sq u ≤ Orientation.sq (gamma u) ∧
    Orientation.sq (gamma u) ≤ 6 * Orientation.sq u := by
  have he : Orientation.sq (gamma u) = 3*(u.1^2+u.1*u.2+u.2^2) := by
    simp [Orientation.sq,dot,gamma]
    linear_combination (u.1+u.2/2)^2 * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
  rw [he]
  unfold Orientation.sq dot
  constructor <;> linarith only [sq_nonneg (u.1-u.2),sq_nonneg (u.1+u.2),sq_nonneg u.1,
    sq_nonneg u.2]

lemma total3_nonneg (z : Bonds Λ) : 0 ≤ total3 z := sum_nonneg fun _ _ => sq3_nonneg _

lemma sum_bind (z : Bonds Λ) :
    (∑ e ∈ edges Λ, Orientation.sq (realBonds Λ z e)) +
      (∑ e ∈ edges Λ, realTurns Λ z e ^ 2) ≤ 6 * total3 z := by
  rw [← sum_add_distrib,← sum_attach (edges Λ),total3,Finset.univ_eq_attach,mul_sum]
  apply sum_le_sum
  intro i _
  simp [realBonds,realTurns,realExtend,i.property,sq3]
  have h := (gamma_norm (z i).1).2
  simp only [Orientation.sq,dot] at h ⊢
  linarith only [h,sq_nonneg (z i).2]

lemma real_charge_bound (z : Bonds Λ) : realChargeCost z ≤ 216 * total3 z := by
  have h : realChargeCost z ≤ ∑ f ∈ faces Λ,
      Orientation.sq (localQ (realBonds Λ z) (realTurns Λ z) f) := by
    rw [← sum_attach (faces Λ),realChargeCost,Finset.univ_eq_attach]
    apply sum_le_sum
    intro i _
    have hh := (gamma_norm (realCharge Λ z i)).1
    change Orientation.sq (realCharge Λ z i) ≤ Orientation.sq (gamma (unGamma (physQ Λ z i))) at hh
    rw [gamma_inv] at hh; exact hh
  have hn := sum_nonneg (s := edges Λ) fun e _ => sq_nonneg' (realBonds Λ z e)
  linarith only [h,hn,q_bound (realBonds_out z) (realTurns_out z),sum_bind z]

lemma tree_bound (z : Bonds Λ) : treeCost z ≤ total3 z := by
  have hinj : Function.Injective (treeEdge (Λ := Λ)) := by
    intro i j h
    exact Subtype.ext (congrArg (fun e : ↥(edges Λ) => e.val.1) h)
  have he := sum_le_sum_of_subset_of_nonneg
    (f := fun e => sq3 (z e)) (subset_univ (univ.image (treeEdge (Λ := Λ))))
    (fun _ _ _ => sq3_nonneg _)
  rw [sum_image hinj.injOn] at he
  exact (sum_le_sum (s := univ) fun i _ =>
    show (z (treeEdge i)).2^2 ≤ sq3 (z (treeEdge i)) from
      le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans he

lemma phys_bound (z : Bonds Λ) {E : ℝ} (hE : 0 < E) :
    physicalCost E z ≤ 300 * (1+E) * total3 z := by
  have h := hotcomp (realBonds_out z) (realTurns_out z) one_pos one_pos hE 0
  rw [lift_action,one_mul,one_mul,action] at h
  have hn := sum_nonneg (s := faces Λ) (fun f _ =>
    sq_nonneg' (localQ (realBonds Λ z) (realTurns Λ z) f))
  have ht := sum_bind z
  have hz := total3_nonneg z
  unfold physicalCost
  linarith only [h,hn,ht,hz,mul_le_mul_of_nonneg_left ht hE.le,mul_nonneg hE.le hz]

namespace Template
variable (L : Template Λ K)

def scale (K : ℝ) := (301 * (2*(1+144*K*216)) + 216)/π
lemma scale_pos (hk : 0 < K) : 0 < scale K := by unfold scale; positivity

lemma projected_bound (hk : 0 < K) (z : Bonds Λ) :
    total3 (L.proj z) ≤ 2*(1+144*K*216) * total3 z := by
  have hl := (L.lift_norm hk (realCharge Λ z)).trans
    (mul_le_mul_of_nonneg_left (real_charge_bound z) (by positivity))
  have hu : total3 (L.proj z) ≤ 2*(total3 z + total3 (L.liftReal (realCharge Λ z))) := by
    unfold total3
    rw [← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro e _
    have hn (a : Offset) : sq3 (-a) = sq3 a := by simp [sq3]
    change sq3 (z e - L.liftReal (realCharge Λ z) e) ≤ _
    rw [sub_eq_add_neg]
    exact (sq3_two _ _).trans_eq (by rw [hn])
  linarith only [hl,hu]

theorem penalty_bound (hk : 0 < K) {β E : ℝ} (hb : 0 < β) (he : 0 < E)
    (z : Bonds Λ) : L.penalty β E z ≤ π * (scale K * (β*(1+E))) * total3 z := by
  rw [L.penalty_eval,← mul_assoc π,scale,mul_div_cancel₀ _ pi_pos.ne',
    show (301 * (2*(1+144*K*216)) + 216) * (β*(1+E)) * total3 z =
      β * ((301 * (2*(1+144*K*216)) + 216) * (1+E) * total3 z) by ring]
  apply mul_le_mul_of_nonneg_left _ hb.le
  have h := L.projected_bound hk z
  linarith only [phys_bound (L.proj z) he, tree_bound (L.proj z),real_charge_bound z,
    mul_le_mul_of_nonneg_left h (show 0 ≤ 1+E by positivity),mul_nonneg he.le (total3_nonneg z),
    mul_nonneg he.le (total3_nonneg (L.proj z))]

end Template
end Melting.Hot

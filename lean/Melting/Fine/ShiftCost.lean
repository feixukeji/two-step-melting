import Melting.Fine.LocalRotation

noncomputable section
open Orientation Real MeasureTheory Finset
namespace Melting.Fine.Strain

structure Small (r : ℝ) : Prop where
  pos : 0 < r
  freq : 4*r ≤ π
  scale : π*r ≤ eps/4
  bound : price r ≤ 1

variable {Λ : Region} {r B : ℝ} {H : Edge → ℝ}

private lemma sq_two (n : ℕ) : (n:ℝ)^2/2 ≤ (2:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases h : n ≤ 2
    · interval_cases n <;> norm_num
    rw [pow_succ (2:ℝ) n]
    have hh : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    push_cast
    nlinarith

def budget (Λ : Region) (B : ℝ) :=
  6144 * (edges Λ).card + 48*B^2*(rim Λ).card

lemma budget_nn (Λ : Region) (B : ℝ) : 0 ≤ budget Λ B := by unfold budget; positivity

lemma budget_bound (h : Small r) (Λ : Region) (B : ℝ) :
    (∑ A ∈ (edges Λ).powerset, workCost Λ A B * W Λ (π*r) 0 A) ≤
      budget Λ B * total Λ (π*r) 0 := by
  have hh := rare Λ (mul_pos pi_pos h.pos) h.scale
  let w := W Λ (π*r) 0
  have hs (i : Edge) :
      (∑ A ∈ (edges Λ).powerset, ((cluster i A).card:ℝ)^2 * w A) ≤
        24 * total Λ (π*r) 0 := by
    have hi := cluster_moment hh i (fun n => (n:ℝ)^2/2) (fun n => by positivity) sq_two
    simp only [div_mul_eq_mul_div,← sum_div] at hi
    unfold total w
    linarith only [hi]
  have he := sum_le_sum (s := edges Λ) (fun i _ => hs i)
  rw [sum_comm,sum_const,nsmul_eq_mul] at he
  have ht := touched_mean hh (rim Λ)
  simp only [workCost,add_mul,sum_mul,mul_assoc,sum_add_distrib,← mul_sum]
  unfold total w at *
  unfold budget
  linarith only [he,mul_le_mul_of_nonneg_left ht (sq_nonneg B)]

lemma rotation_pair (h : Small r) (hs : Smooth H B) {A : Edges} (ha : A ⊆ edges Λ) (t : ℝ) :
    2*(1-curvature r*t^2*workCost Λ A B) * W Λ (π*r) 0 A ≤
      W Λ (π*r) (t • liftRot H) A + W Λ (π*r) ((-t) • liftRot H) A := by
  rw [local_rotation ha,local_rotation ha H (-t)]
  let U := t • subtracted Λ H A
  let c := fun e => curvature r*size (U e)
  have hc (e) : 0 ≤ c e := mul_nonneg (curvature_nonneg _) (size_nonneg _)
  have hu : ∑ e ∈ A, c e ≤ curvature r*t^2*workCost Λ A B := by
    simp only [c,U,Pi.smul_apply,size_smul,← mul_assoc,← mul_sum]
    exact mul_le_mul_of_nonneg_left (cost_bound hs ha)
      (mul_nonneg (curvature_nonneg _) (sq_nonneg _))
  have hr := mul_pos pi_pos h.pos
  unfold W
  rw [← integral_add (term_int hr h.scale _ _) (term_int hr h.scale _ _),← integral_const_mul]
  apply integral_mono ((term_int hr h.scale _ _).const_mul _)
    ((term_int hr h.scale _ _).add (term_int hr h.scale _ _))
  intro z
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hu 1)
    (by norm_num : (0:ℝ) ≤ 2)) (term_nonneg hr h.scale 0 A z))
  have hp := prod_lower (A := A)
    (f := fun e => small (π*r) (Upper.link z e+U e))
    (g := fun e => small (π*r) (Upper.link z e+ -U e))
    (h := fun e => small (π*r) (Upper.link z e))
    (fun _ => small_nonneg hr h.scale _) (fun _ => small_nonneg hr h.scale _)
    (fun _ => small_nonneg hr h.scale _) hc (fun e => sharp_pair h.pos h.freq h.scale h.bound _ _)
  simpa only [Pi.add_apply,term,U,Pi.smul_apply,Pi.zero_apply,add_zero,neg_smul,
    Pi.neg_apply] using hp

theorem rotation_total (h : Small r) (hs : Smooth H B) (Λ : Region) (t : ℝ) :
    2*(1-curvature r*t^2*budget Λ B) * total Λ (π*r) 0 ≤
      total Λ (π*r) (t • liftRot H) + total Λ (π*r) ((-t) • liftRot H) := by
  have hh := sum_le_sum (s := (edges Λ).powerset)
    (fun A hA => rotation_pair h hs (mem_powerset.mp hA) t)
  have ht := mul_le_mul_of_nonneg_left (budget_bound h Λ B)
    (mul_nonneg (curvature_nonneg r) (sq_nonneg t))
  simp only [mul_sub,sub_mul,mul_one,mul_assoc,sum_sub_distrib,sum_add_distrib,← mul_sum] at hh
  unfold total at *
  linarith only [ht,hh]

end Melting.Fine.Strain

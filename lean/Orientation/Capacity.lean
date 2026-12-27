import Orientation.Variational
import Orientation.Strain

/-! A dyadic logarithmic test for the upper position bound. Its constituent
ramps have disjoint bond gradients, with uniformly bounded energies. -/
noncomputable section
open Finset Real
namespace Orientation

def boxDist (x y : T) := max |y.1-x.1| |y.2-x.2|

lemma radius_box (x y : T) : radius x y ≤ 2*(boxDist x y : ℝ) := by
  let m := (x.1:ℝ) - y.1
  let n := (x.2:ℝ) - y.2
  have hx : |m| ≤ (boxDist x y:ℝ) := by
    simp [boxDist,m,abs_sub_comm (x.1:ℝ) (y.1:ℝ)]
  have hy : |n| ≤ (boxDist x y:ℝ) := by
    simp [boxDist,n,abs_sub_comm (x.2:ℝ) (y.2:ℝ)]
  have hp := (abs_nonneg _).trans hx
  rw [radius,sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [← lat_sub,lattice_square]
  simp only [Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at h₁ h₂
  change m^2 + m*n + n^2 ≤ _
  linarith only [h₁,h₂,sq_nonneg (m-n),sq_nonneg (boxDist x y : ℝ)]

lemma box_step (x : T) (e : Edge) :
    boxDist x (head e) ≤ boxDist x (tail e) + 1 ∧
    boxDist x (tail e) ≤ boxDist x (head e) + 1 := by
  obtain ⟨y,i⟩ := e
  fin_cases i <;> simp [boxDist,head,tail,a,b,abs_eq_max_neg] <;> omega

def clip (m : ℕ) (r : ℤ) : ℤ := min m (max 0 (2*(m:ℤ)-r))
def tent (x : T) (m : ℕ) (z : T) := (clip m (boxDist x z) : ℝ) / m

lemma tent_inner {x z : T} {m : ℕ} (hm : 0 < m) (hz : boxDist x z ≤ m) :
    tent x m z = 1 := by
  unfold tent
  rw [show clip m (boxDist x z) = m by unfold clip; omega]
  simp [hm.ne']
lemma tent_outer {x z : T} {m : ℕ} (hz : 2*(m:ℤ) ≤ boxDist x z) : tent x m z = 0 := by
  unfold tent
  rw [show clip m (boxDist x z) = 0 by unfold clip; omega]
  simp

private lemma edge_strip (x : T) (m : ℕ) (e : Edge)
    (hn : tent x m (head e) - tent x m (tail e) ≠ 0) :
    (m:ℤ) ≤ min (boxDist x (head e)) (boxDist x (tail e)) ∧
    min (boxDist x (head e)) (boxDist x (tail e)) < 2*(m:ℤ) := by
  have h : clip m (boxDist x (head e)) ≠ clip m (boxDist x (tail e)) := by
    intro h
    exact hn (by simp [tent,h])
  have := box_step x e
  unfold clip at h
  omega

private lemma tent_step (x : T) (m : ℕ) (e : Edge) :
    bondCost (tent x m) e ≤ 1/(m:ℝ)^2 := by
  have hs := box_step x e
  have hi : |clip m (boxDist x (head e)) - clip m (boxDist x (tail e))| ≤ 1 := by
    unfold clip
    rw [abs_le]
    omega
  have hr : |(clip m (boxDist x (head e)):ℝ) - clip m (boxDist x (tail e))| ≤ 1 :=
    by exact_mod_cast hi
  unfold bondCost tent
  rw [← sub_div,div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simpa using pow_le_pow_left₀ (abs_nonneg _) hr 2

def box (x : T) (m : ℕ) : Region :=
  Icc (x.1-2*m) (x.1+2*m) ×ˢ Icc (x.2-2*m) (x.2+2*m)

lemma box_card (x : T) (m : ℕ) : (box x m).card = (4*m+1)^2 := by
  rw [box,card_product,Int.card_Icc,Int.card_Icc,pow_two]
  congr 1 <;> omega

lemma edges_card (Λ : Region) : (edges Λ).card ≤ 6 * Λ.card := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun (x : T) (_ : x ∈ Λ) => (card_stars x).1)).trans
  simp [mul_comm]

lemma tent_cost (x : T) {m : ℕ} (hm : 0 < m) (D : Finset Edge) :
    totalCost (tent x m) D ≤ 150 := by
  let S := D ∩ edges (box x m)
  have hz : ∀ z, z ∉ box x m → tent x m z = 0 := by
    intro z hn
    apply tent_outer
    simp [box] at hn
    unfold boxDist
    simp only [abs_eq_max_neg]
    omega
  have he : totalCost (tent x m) D = ∑ e ∈ S, bondCost (tent x m) e := by
    symm
    apply sum_subset inter_subset_left
    intro e hd h
    have hn : e ∉ edges (box x m) := fun hi => h (mem_inter.mpr ⟨hd,hi⟩)
    rw [edge_mem_iff,not_or] at hn
    simp [bondCost,hz _ hn.1,hz _ hn.2]
  rw [he]
  apply (sum_le_card_nsmul S _ _ (fun e _ => tent_step x m e)).trans
  rw [nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  have h := (card_le_card (inter_subset_right (s₁ := D) (s₂ := edges (box x m)))).trans
    (edges_card (box x m))
  rw [box_card] at h
  have h' : S.card ≤ 150 * m^2 := h.trans (by
    have h1 : 4*m+1 ≤ 5*m := by omega
    exact (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left h1 2)).trans_eq (by ring))
  exact_mod_cast h'

def profile (x : T) (n : ℕ) (z : T) := ∑ j ∈ range n, tent x (2^j) z

lemma profile_center (x : T) (n : ℕ) : profile x n x = n := by
  have hh (j : ℕ) : tent x (2^j) x = 1 :=
    tent_inner (by positivity) (by simp [boxDist])
  simp [profile,hh]

lemma profile_outside {x z : T} {n : ℕ} (hz : 2 * (2:ℝ)^n ≤ radius x z) :
    profile x n z = 0 := by
  unfold profile
  apply sum_eq_zero
  intro j hj
  apply tent_outer
  have hn : ((2:ℤ)^n) ≤ boxDist x z := by
    exact_mod_cast (show (2:ℝ)^n ≤ boxDist x z by linarith [radius_box x z])
  have hh : (2:ℕ) * 2^j ≤ 2^n := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (mem_range.mp hj)
  exact le_trans (by exact_mod_cast hh : (2:ℤ)*↑((2:ℕ)^j) ≤ (2:ℤ)^n) hn

lemma profile_cost (x : T) (n : ℕ) (D : Finset Edge) :
    totalCost (profile x n) D ≤ 150 * n := by
  induction n with
  | zero => simp [totalCost,bondCost,profile]
  | succ n ih =>
    have he (e : Edge) : bondCost (profile x (n+1)) e =
        bondCost (profile x n) e + bondCost (tent x (2^n)) e := by
      have hp (z : T) : profile x (n+1) z = profile x n z + tent x (2^n) z :=
        sum_range_succ _ _
      unfold bondCost
      rw [hp,hp,add_sub_add_comm]
      by_cases h : tent x (2^n) (head e) - tent x (2^n) (tail e) = 0
      · simp [h]
      have hh := (edge_strip x _ _ h).1
      have hz : profile x n (head e) - profile x n (tail e) = 0 := by
        unfold profile
        rw [← sum_sub_distrib]
        apply sum_eq_zero
        intro i hi
        by_contra hn
        have ht := (edge_strip x _ _ hn).2
        have hpow : 2*(2:ℕ)^i ≤ 2^n := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right (by norm_num) (mem_range.mp hi)
        omega
      simp [hz]
    unfold totalCost
    simp_rw [he,sum_add_distrib]
    have ht := tent_cost x (show 0 < 2^n by positivity) D
    unfold totalCost at ih ht
    push_cast
    linarith

end Orientation

import Melting.Fine.Upper.Heat
import Melting.Fine.Upper.Rotation

/-! Clipping an ordinary Euclidean logarithm on two radii. Summation
of the three squared directional differences retains isotropy. -/
noncomputable section
open Orientation Real Finset
open Melting.Hot (radius_triangle radius_bond)
namespace Melting.Fine.Upper
def height (z : T) (h R : ℝ) (y : T) :=
  max 0 (log R - log (max h (radius z y)))
def delta (z : T) (e : Edge) := radius z (head e)^2-radius z (tail e)^2
variable {z y : T} {h R : ℝ}

lemma near (z y : T) (i : Fin 3) :
    |radius z (tail (y,i))-radius z y| ≤ 1 ∧
    |radius z (head (y,i))-radius z y| ≤ 1 := by
  have hh (i : Fin 3) (ht : tail (y,i) = y) :
      |radius z (head (y,i))-radius z y| ≤ 1 := by
    have h₁ := radius_triangle z y (head (y,i))
    have h₂ := radius_triangle z (head (y,i)) y
    have h₃ := radius_bond (y,i)
    rw [ht] at h₃
    rw [abs_le]; constructor <;> linarith [h₃.1,h₃.2]
  have ha : |radius z (y+a)-radius z y| ≤ 1 := hh 0 rfl
  have hb : |radius z (y+b)-radius z y| ≤ 1 := hh 1 rfl
  fin_cases i <;> simp [tail,head,ha,hb]

lemma delta_sum (z y : T) :
    ∑ i : Fin 3, (delta z (y,i))^2 ≤ 6*(radius z y+1)^2 := by
  have he : delta z (y,0)^2 + delta z (y,1)^2 + delta z (y,2)^2 =
      6*radius z y^2 + 2*delta z (y,0)+2*delta z (y,1)-2 := by
    let u := lat y-lat z
    have hv (x : T) : radius z x ^2 = Orientation.sq (lat x-lat z) := by
      rw [radius_symm,radius_sq]
    have h₁ : delta z (y,0) = 2*u.1+1 := by
      rw [delta,hv,hv]; simp [u,head,tail,Orientation.sq,dot,a,lat,cart]; ring
    have h₂ : delta z (y,1) = u.1+√3*u.2+1 := by
      rw [delta,hv,hv]
      have ht : lat (y+b)-lat z = u + (1/2,√3/2) := by
        rw [lat_add]
        have hh : lat b = (1/2,√3/2) := by simp [b,lat,cart]
        rw [hh]; unfold u; abel
      change Orientation.sq (lat (y+b)-lat z) - Orientation.sq u = _
      rw [ht]; simp [Orientation.sq,dot]
      linear_combination 1/4 * sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    have h₃ : delta z (y,2) = delta z (y,1)-delta z (y,0) := by
      simp [delta,head,tail]
    rw [h₃,h₂,h₁,hv]
    change _ = 6*Orientation.sq u + _ + _ - _
    simp only [Orientation.sq,dot]
    linear_combination 2*u.2^2*sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have ht (i : Fin 3) (hi : tail (y,i) = y) : delta z (y,i) ≤ 2*radius z y+1 := by
    have ht := (abs_le.mp (near z y i).2).2
    rw [delta,hi]
    nlinarith [radius_nn z (head (y,i))]
  rw [Fin.sum_univ_three,he]
  linarith only [ht 0 rfl,ht 1 rfl,radius_nn z y]

lemma log_diff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (log a-log b)*b ≤ a-b := by
  rw [← log_div ha.ne' hb.ne']
  apply (mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos ha hb)) hb.le).trans
  rw [sub_mul,div_mul_cancel₀ _ hb.ne',one_mul]

lemma clipped {a b c : ℝ} (hh : 0 < h) (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 < c)
    (h₁ : c ≤ max h a) (h₂ : c ≤ max h b) :
    |max 0 (log R-log (max h a))-max 0 (log R-log (max h b))| * c ≤ |a-b| := by
  have hl : |log (max h a)-log (max h b)| * c ≤ |a-b| := by
    have h' (u v : ℝ) (hv : c ≤ max h v) :
        (log (max h u)-log (max h v))*c ≤ |u-v| := by
      by_cases ht : 0 ≤ log (max h u)-log (max h v)
      · apply (mul_le_mul_of_nonneg_left hv ht).trans
        apply (log_diff (lt_max_of_lt_left hh) (lt_max_of_lt_left hh)).trans
        exact (le_abs_self _).trans (by simpa [max_comm h] using abs_max_sub_max_le_abs u v h)
      exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht) hc.le).trans (abs_nonneg _)
    rw [← abs_of_pos hc,← abs_mul,abs_le]
    have ht := h' b a h₁
    rw [abs_sub_comm] at ht
    exact ⟨by linarith, h' a b h₂⟩
  apply le_trans _ hl
  apply mul_le_mul_of_nonneg_right _ hc.le
  simpa [max_comm (0:ℝ),abs_sub_comm] using abs_max_sub_max_le_abs (log R-log (max h a))
    (log R-log (max h b)) (0:ℝ)

lemma height_grad (hh : 0 < h) (z : T) (R : ℝ) (e : Edge) :
    |grad (height z h R) e| ≤ 1/h := by
  rw [le_div_iff₀ hh]
  apply (clipped hh (radius_nn _ _) (radius_nn _ _) hh (le_max_left _ _) (le_max_left _ _)).trans
  rw [abs_le]
  constructor <;> linarith [(radius_bond e).1,(radius_bond e).2,
    radius_triangle z (head e) (tail e),radius_triangle z (tail e) (head e)]

lemma ring_grad (hh : 0 < h) (hy : 1 < radius z y) (i : Fin 3) :
    |grad (height z h R) (y,i)| * (2*(radius z y-1)^2) ≤ |delta z (y,i)| := by
  let e := (y,i)
  let r := radius z y - 1
  have hr : 0 < r := sub_pos.mpr hy
  have h₁ : r ≤ radius z (head e) := by
    unfold r e; linarith [(abs_le.mp (near z y i).2).1]
  have h₂ : r ≤ radius z (tail e) := by
    unfold r e; linarith [(abs_le.mp (near z y i).1).1]
  have hs : 2*r ≤ radius z (head e) + radius z (tail e) := by linarith
  have ht : |grad (height z h R) e| * r ≤ |radius z (head e)-radius z (tail e)| :=
    clipped hh (radius_nn _ _) (radius_nn _ _) hr (h₁.trans (le_max_right _ _))
      (h₂.trans (le_max_right _ _))
  change _ * (2*r^2) ≤ |delta z e|
  rw [delta,sq_sub_sq,abs_mul,
    abs_of_pos (lt_of_lt_of_le (by positivity : 0 < 2*r) hs),mul_comm (_ + _)]
  exact (le_of_eq (by ring : |grad (height z h R) e| * (2*r^2) =
    |grad (height z h R) e| * r*(2*r))).trans (mul_le_mul ht hs (by positivity) (abs_nonneg _))

end Melting.Fine.Upper

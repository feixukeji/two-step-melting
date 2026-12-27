import Melting.Upper.Shells
import Melting.Upper.ScalarCost

/-! A slowly varying imaginary rotation. Both face orientations reduce
to a single height difference. The resulting map into bonds has no
longitudinal cost. -/
noncomputable section
open Orientation Real Finset
namespace Melting.Upper.Twist

variable {m : ℕ}

def tangent (e : Edge) := latticeCoords (J (dir e))
def row (m : ℕ) (r : ℝ) (e : Edge) := (r*height m (tail e)) • tangent e
def shift (m : ℕ) (r : ℝ) : Field m := fun e => row m r e

lemma cart_smul' (r : ℝ) (x : V) : cart (r • x) = r • cart x := by
  ext <;> simp [cart]; all_goals ring

lemma norm_coords (x : V) : ‖latticeCoords x‖^2 ≤ 2*Orientation.sq x := by
  have he (v : V) : ‖v‖^2 ≤ 2*Orientation.sq (cart v) := by
    rw [Gaussian.cart_metric,Prod.norm_def]
    rcases le_total ‖v.1‖ ‖v.2‖ with h|h
    · rw [max_eq_right h,Real.norm_eq_abs,sq_abs,metricSq]
      nlinarith [sq_nonneg (v.1+v.2)]
    · rw [max_eq_left h,Real.norm_eq_abs,sq_abs,metricSq]
      nlinarith [sq_nonneg (v.1+v.2)]
  simpa only [cart_latticeCoords] using he (latticeCoords x)

lemma tangent_bound (e : Edge) : ‖tangent e‖ ≤ 2 := by
  have h := norm_coords (J (dir e))
  rw [dir_unit] at h
  unfold tangent
  nlinarith

lemma outside (hm : Large m) {x : T} (hx : x ∉ hex m) : height m x = 0 :=
  by_contra fun hn => hx (height_support hm hn (by simp))

lemma shift_apply (hm : Large m) (r : ℝ) (e : Edge) :
    embed (shift m r) e = (r*height m (tail e)) • J (dir e) := by
  by_cases h : e ∈ edges (hex m)
  · simp only [embed,h,↓reduceDIte,shift,row,tangent,cart_smul',cart_latticeCoords]
  · have hn := (not_or.mp (mt (edge_mem_iff _ _).mpr h)).1
    simp [embed,h,outside hm hn]

lemma shift_P (hm : Large m) (r : ℝ) (e : Edge) : P (embed (shift m r)) e = 0 := by
  rw [P,shift_apply hm]
  simp [dot,J]
  ring

def baseEdge (f : Face) : Edge := (f.1,if f.2 then 0 else 2)
def axis (f : Face) : Edge := (f.1,if f.2 then 2 else 0)

lemma baseEdge_inj : Function.Injective baseEdge := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  cases i <;> cases j <;> simp_all [baseEdge]

lemma curl_shift (hm : Large m) (r : ℝ) (f : Face) :
    curl (embed (shift m r)) f =
      (r * (height m (head (baseEdge f)) - height m (tail (baseEdge f)))) •
        (if f.2 then J (dir (axis f)) else -J (dir (axis f))) := by
  obtain ⟨x,i⟩ := f
  cases i <;> ext <;> simp [curl,shift_apply hm,baseEdge,axis,tail,head,J] <;> ring

lemma curl_sq (hm : Large m) (r : ℝ) (f : Face) :
    Orientation.sq (curl (embed (shift m r)) f) =
      (r * (height m (head (baseEdge f)) - height m (tail (baseEdge f))))^2 := by
  rw [curl_shift hm]
  have h (x : V) (t : ℝ) : Orientation.sq (t • x) = t^2 * Orientation.sq x := by
    simp [Orientation.sq,dot]; ring
  rw [h]
  split
  · rw [dir_unit,mul_one]
  · have hh : Orientation.sq (-J (dir (axis f))) = 1 := by
      simpa [Orientation.sq,dot] using dir_unit (axis f)
    rw [hh,mul_one]

lemma cost (hm : Large m) (r : ℝ) :
    Gaussian.cost (shift m r) ≤ 3456*r^2*(1+log m) := by
  let R := fun e => (r * (height m (head e) - height m (tail e)))^2
  have hb (e : Edge) : R e ≤ 64*r^2*decay m (tail e)^2 := by
    have he := height_coarse m _ _ _ (grid_neighbor e)
    rw [abs_sub_comm] at he
    norm_num at he
    have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at hh
    unfold R
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg r)]
  have h₀ (e) (he : e ∉ edges (hex m)) : R e = 0 := by
    rw [edge_mem_iff,not_or] at he
    simp [R,outside hm he.1,outside hm he.2]
  simp only [Gaussian.cost,quad,shift_P hm,zero_pow (by decide : 2 ≠ 0),sum_const_zero,zero_add,
    curl_sq hm]
  change ∑ f ∈ faces (hex m), R (baseEdge f) ≤ _
  rw [← sum_image baseEdge_inj.injOn]
  apply le_trans (b := ∑ e ∈ edges (hex m), R e)
  · let S := (faces (hex m)).image baseEdge
    apply le_trans (b := ∑ e ∈ S ∩ edges (hex m), R e)
    · exact (sum_subset inter_subset_left fun i hi h =>
        h₀ i (fun hh => h (mem_inter.mpr ⟨hi,hh⟩))).symm.le
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => sq_nonneg _
  apply (sum_le_sum fun e _ => hb e).trans
  rw [← mul_sum]
  have hh := count_tails m (fun x => decay m x^2) (fun _ => sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg r),
    mul_le_mul_of_nonneg_left (decay_sum_log hm) (sq_nonneg r)]

lemma curl_small (hm : Large m) (r : ℝ) (f : Face) :
    ‖latticeCoords (curl (embed (shift m r)) f)‖ ≤ 8*|r|/√m := by
  have hp : 0 < (m:ℝ) := by linarith [hm.1]
  have he := height_uniform hm _ _ _ (grid_neighbor (baseEdge f))
  rw [abs_sub_comm] at he
  have hb : |r*(height m (head (baseEdge f))-height m (tail (baseEdge f)))| ≤
      4*|r|/√m := by
    rw [abs_mul]; apply (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans
    norm_num; exact le_of_eq (by ring)
  have hh := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hh
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply (norm_coords _).trans
  rw [curl_sq hm]
  rw [show 8*|r|/√m = 2*(4*|r|/√m) by ring]
  linarith only [hh,sq_nonneg (4*|r|/√m)]

lemma source_gain (hm : Large m) (r a : ℝ) :
    Gaussian.source (hex m) a (shift m r) = a*(r*height m 0) := by
  have h (e : Edge) (he : e ∈ starEdges 0) : height m (tail e) = height m 0 := by
    have hn : grid 0 (tail e) ≤ 1 := by
      rw [star_end] at he
      rcases he with h|h
      · rw [← h,grid_self]; omega
      · rw [h,grid_symm]; exact grid_neighbor e
    have hr : 2 ≤ √(m:ℝ) := by rw [le_sqrt (by norm_num) (by positivity)]; linarith [hm.1]
    have hg := (show (grid 0 (tail e):ℝ) ≤ 1 by exact_mod_cast hn)
    unfold height radial
    rw [grid_self,max_eq_left (by linarith : 1+(grid 0 (tail e):ℝ) ≤ √m)]
    simp [max_eq_left (by linarith : (1:ℝ) ≤ √m)]
  have hv (e) (he : e ∈ starEdges 0) : dot (J (dir e)) (embed (shift m r) e) = r*height m 0 := by
    rw [shift_apply hm,h e he]
    calc
      _ = (r*height m 0) * Orientation.sq (J (dir e)) := by simp [dot,Orientation.sq]; ring
      _ = _ := by rw [dir_unit,mul_one]
  change a * spin 0 (embed (shift m r)) = _
  rw [spin_apply,sum_congr rfl hv,sum_const,star_size,nsmul_eq_mul]
  push_cast; ring

end Melting.Upper.Twist

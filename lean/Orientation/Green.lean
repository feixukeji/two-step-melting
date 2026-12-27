import Orientation.Fan

/-! Realizing the averaging flow twice on opposite halves of a rhombus.
Both lattice coordinate directions split into a pair of unit bonds. -/
noncomputable section
open Real Finset
namespace Orientation

def bondCost (u : T → ℝ) (e : Edge) := (u (head e) - u (tail e))^2
def totalCost (u : T → ℝ) (D : Finset Edge) := ∑ e ∈ D, bondCost u e

private def grid (x : T) (h rev : Bool) (i j : ℕ) : T :=
  let v : T := if h then (j,(i:ℤ)-2*j) else ((i:ℤ)-2*j,j)
  if rev then x-v else x+v

private def stepEdge (h rev side : Bool) (z : T) : Edge :=
  if h then
    if side then (if rev then z-a else z-b,2) else (if rev then z-b else z,1)
  else
    if side then (if rev then z-b else z-a,2) else (if rev then z-a else z,0)

private lemma step_inj (h rev side : Bool) : Function.Injective (stepEdge h rev side) := by
  intro z y he
  cases h <;> cases rev <;> cases side <;> simpa [stepEdge] using he

private lemma grid_inj (x : T) (h rev : Bool) (i j k l : ℕ) :
    grid x h rev i j = grid x h rev k l → i = k ∧ j = l := by
  cases h <;> cases rev <;> simp [grid] <;> omega

private def layer (u : T → ℝ) (x : T) (h rev : Bool) : Layers :=
  fun i j => u (grid x h rev i j)

private lemma links (u : T → ℝ) (x : T) (h rev : Bool) (i j : ℕ) :
    rowCost (layer u x h rev) i j =
      bondCost u (stepEdge h rev false (grid x h rev i j)) +
      bondCost u (stepEdge h rev true (grid x h rev i j)) := by
  obtain ⟨p,q⟩ := x
  cases h <;> cases rev <;>
    simp [rowCost,layer,grid,bondCost,stepEdge,head,tail,a,b,Prod.mk_sub_mk,Prod.mk_add_mk] <;>
    ring_nf

private lemma one_side (u : T → ℝ) (D : Finset Edge)
    (hu : ∀ e, e ∉ D → bondCost u e = 0) (x : T) (h rev side : Bool) (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range (i+1), bondCost u (stepEdge h rev side (grid x h rev i j)) ≤
      totalCost u D := by
  let S := (range n).sigma (fun i => range (i+1))
  let f : (Σ _ : ℕ, ℕ) → Edge := fun p => stepEdge h rev side (grid x h rev p.1 p.2)
  have hf : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    obtain ⟨rfl,rfl⟩ := grid_inj x h rev i j k l (step_inj h rev side he)
    rfl
  rw [sum_sigma']
  change ∑ p ∈ S, bondCost u (f p) ≤ _
  rw [← sum_image hf.injOn]
  calc
    _ ≤ ∑ e ∈ D ∪ S.image f, bondCost u e :=
      sum_le_sum_of_subset_of_nonneg subset_union_right fun _ _ _ => sq_nonneg _
    _ = totalCost u D := (sum_subset subset_union_left fun e _ he => hu e he).symm

private lemma cost_bound (u : T → ℝ) (D : Finset Edge) (hu : ∀ e, e ∉ D → bondCost u e = 0)
    (x : T) (h rev : Bool) (n : ℕ) :
    (rowMean (layer u x h rev) n - u x)^2 ≤ (1 + log n) * (2 * totalCost u D) := by
  have hz : layer u x h rev 0 0 = u x := by
    obtain ⟨p,q⟩ := x
    cases h <;> cases rev <;> simp [layer,grid,Prod.mk_add_mk,Prod.mk_sub_mk]
  have hh := fan_estimate (layer u x h rev) n
  rw [hz] at hh
  apply hh.trans
  have hl : 0 ≤ 1 + log n := by
    by_cases hn : n = 0
    · simp [hn]
    exact add_nonneg zero_le_one (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))
  apply mul_le_mul_of_nonneg_left _ hl
  unfold fanCost
  simp_rw [links,sum_add_distrib]
  rw [two_mul]
  exact add_le_add (one_side u D hu _ _ _ _ _) (one_side u D hu _ _ _ _ _)

def move (x : T) (h : Bool) (n : ℕ) : T :=
  if h then (x.1+n,x.2) else (x.1,x.2+n)

private lemma means_eq (u : T → ℝ) (x : T) (h : Bool) (n : ℕ) :
    rowMean (layer u x h false) n = rowMean (layer u (move x h n) h true) n := by
  unfold rowMean
  rw [← sum_range_reflect (layer u (move x h n) h true n) (n+1)]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  unfold layer
  congr 1
  cases h <;> ext <;> simp [grid,move,hj'] <;> omega

theorem axis_green (u : T → ℝ) (D : Finset Edge) (hu : ∀ e, e ∉ D → bondCost u e = 0)
    (x : T) (h : Bool) (n : ℕ) :
    (u (move x h n) - u x)^2 ≤ 8 * (1 + log n) * totalCost u D := by
  have h₁ := cost_bound u D hu x h false n
  have h₂ := cost_bound u D hu (move x h n) h true n
  rw [← means_eq] at h₂
  linarith only [h₁,h₂,sq_nonneg (2*rowMean (layer u x h false) n - u (move x h n) - u x)]


private lemma log_axis {n : ℕ} {R : ℝ} (hr : 0 ≤ R) (hn : (n:ℝ) ≤ 2 * R) :
    1 + log n ≤ 4 * log (2 + R) := by
  have hh : 1/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at h
    linarith
  have h₂ := log_le_log (show (0:ℝ) < 2 by norm_num) (show 2 ≤ 2+R by linarith)
  by_cases h : n = 0
  · simp only [h,Nat.cast_zero,log_zero]; linarith
  have hl := log_le_log (show (0:ℝ) < n by positivity)
    (show (n:ℝ) ≤ 2*(2+R) by linarith)
  rw [log_mul (by norm_num) (by positivity)] at hl
  linarith

lemma lattice_square (x : T) :
    sq (lat x) = (x.1:ℝ)^2 + x.1 * (x.2:ℝ) + (x.2:ℝ)^2 := by
  simp only [sq,dot,lat,cart]
  linear_combination ((x.2:ℝ)^2 / 4) * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

lemma coord_bound (x y : T) :
    |(x.1:ℝ)-y.1| ≤ 2*radius x y ∧ |(x.2:ℝ)-y.2| ≤ 2*radius x y := by
  have hn : 0 ≤ radius x y := sqrt_nonneg _
  have he : radius x y ^ 2 =
      ((x.1:ℝ)-y.1)^2 + ((x.1:ℝ)-y.1)*((x.2:ℝ)-y.2) + ((x.2:ℝ)-y.2)^2 := by
    unfold radius
    rw [sq_sqrt (sq_nonneg' _),← lat_sub,lattice_square]
    simp
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    linarith [sq_nonneg ((x.1:ℝ)-y.1+2*((x.2:ℝ)-y.2)),sq_nonneg ((x.1:ℝ)-y.1)]
  · apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    linarith [sq_nonneg ((x.2:ℝ)-y.2+2*((x.1:ℝ)-y.1)),sq_nonneg ((x.2:ℝ)-y.2)]

private lemma signed_step (u : T → ℝ) (D : Finset Edge)
    (hu : ∀ e, e ∉ D → bondCost u e = 0)
    (x y : T) (h : Bool) (R : ℝ) (hr : 0 ≤ R)
    (hn : |((if h then x.1 else x.2) : ℝ) - (if h then y.1 else y.2)| ≤ 2*R)
    (hs : (if h then x.2 else x.1) = (if h then y.2 else y.1)) :
    (u x - u y)^2 ≤ 32 * log (2+R) * totalCost u D := by
  have hc : 0 ≤ totalCost u D := sum_nonneg fun _ _ => sq_nonneg _
  have aux (z : T) (n : ℕ) (hN : (n:ℝ) ≤ 2*R) :
      (u (move z h n) - u z)^2 ≤ 32 * log (2+R) * totalCost u D :=
    (axis_green u D hu z h n).trans (mul_le_mul_of_nonneg_right (by
      linarith only [log_axis hr hN]) hc)
  let r := if h then x.1 else x.2
  let s := if h then y.1 else y.2
  have hh : |(r:ℝ) - s| ≤ 2*R := by simpa [r,s,apply_ite] using hn
  rcases le_total s r with hsr | hrs
  · have he : ((r-s).toNat : ℤ) = r-s := Int.toNat_of_nonneg (by omega)
    have hm : move y h (r-s).toNat = x := by
      cases h <;> ext <;> simp [move,r,s] at * <;> omega
    rw [← hm]
    apply aux
    rw [← Int.cast_natCast (R := ℝ),he,Int.cast_sub]
    exact (le_abs_self _).trans hh
  · have he : ((s-r).toNat : ℤ) = s-r := Int.toNat_of_nonneg (by omega)
    have hm : move x h (s-r).toNat = y := by
      cases h <;> ext <;> simp [move,r,s] at * <;> omega
    rw [← hm, sub_sq_comm]
    apply aux
    rw [← Int.cast_natCast (R := ℝ),he,Int.cast_sub]
    exact (le_abs_self _).trans ((abs_sub_comm _ _).le.trans hh)

theorem green (u : T → ℝ) (D : Finset Edge) (hu : ∀ e, e ∉ D → bondCost u e = 0)
    (x y : T) :
    (u x - u y)^2 ≤ 128 * log (2+radius x y) * totalCost u D := by
  have hn : 0 ≤ radius x y := sqrt_nonneg _
  obtain ⟨h₁,h₂⟩ := coord_bound x y
  have ha := signed_step u D hu x (y.1,x.2) true _ hn h₁ rfl
  have hb := signed_step u D hu (y.1,x.2) y false _ hn h₂ rfl
  linarith only [ha,hb,sq_nonneg (u x + u y - 2*u (y.1,x.2))]

end Orientation

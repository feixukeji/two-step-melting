import Orientation.PositionUpper

/-! Finite-volume input and the numerical lower bound on its edge constant. -/
noncomputable section
open MeasureTheory Real
namespace Orientation

def FiniteBounds (w : Core) (β C c ε : ℝ) (K : Prefactor) : Prop :=
  ∀ Λ : Region, Λ.Nonempty →
    EdgeBound (gibbs Λ w β) C β ∧ ChargeBound (gibbs Λ w β) ε ∧
    PositionBound (gibbs Λ w β) C c β K (clearance Λ)

namespace Infinite

lemma norm_sq_le (v : V) : ‖v‖^2 ≤ sq v := by
  simp only [Prod.norm_def,Real.norm_eq_abs,sq,dot]
  rcases le_total |v.1| |v.2| with h|h
  · rw [max_eq_right h,sq_abs]; nlinarith
  · rw [max_eq_left h,sq_abs]; nlinarith

lemma lattice_norm_le (x : T) : ‖x‖^2 ≤ 2 * sq (lat x) := by
  rw [lattice_square,Prod.norm_def,Int.norm_eq_abs,Int.norm_eq_abs]
  rcases le_total |(x.1:ℝ)| |(x.2:ℝ)| with h|h
  · rw [max_eq_right h,sq_abs]; nlinarith [sq_nonneg ((x.1:ℝ) + x.2)]
  · rw [max_eq_left h,sq_abs]; nlinarith [sq_nonneg ((x.1:ℝ) + x.2)]

lemma far (x y : T) {r : ℝ} (h : 2*r ≤ ‖x-y‖) : r ≤ radius x y := by
  have hs := lattice_norm_le (x-y)
  rw [lat_sub] at hs
  unfold radius
  nlinarith [Real.sq_sqrt (sq_nonneg' (lat x-lat y)),Real.sqrt_nonneg (sq (lat x-lat y)),
    norm_nonneg (x-y)]

lemma box_out (x z : T) (m : ℕ) (h : z ∉ box x m) : (m:ℝ) ≤ radius x z := by
  apply far
  simp [box] at h
  rw [Prod.norm_def,Int.norm_eq_abs,Int.norm_eq_abs]
  simp only [Prod.fst_sub,Prod.snd_sub]
  exact_mod_cast (show 2*(m:ℤ) ≤ max |x.1-z.1| |x.2-z.2| by
    simp only [abs_eq_max_neg]; omega)

lemma center_mem (x : T) (m : ℕ) : x ∈ box x m := by simp [box]

/-- The lower bound on the correlation forces a universal lower bound on C.
This absorbs the numerical factor in the matrix bound, even for small input C. -/
theorem min_C {w₀ β C c ε : ℝ} {w : Core} {K : Prefactor}
    (hw : admissibleCore w₀ w) (hb : 0 < β) (hc : 0 < C)
    (H : FiniteBounds w β C c ε K) : 1 ≤ 3000*C := by
  let v : V := (4*π,0)
  let y : T := (4,0)
  have hv : reciprocal v := by
    refine ⟨⟨2,?_⟩,⟨1,?_⟩⟩ <;> norm_num [dot,v,a,b,lat,cart] <;> ring
  have hn : v ≠ 0 := by simp [v,pi_ne_zero]
  have hs := lt_of_le_of_ne (sq_nonneg' v) (Ne.symm (mt sq_eq_zero.mp hn))
  have hr : radius 0 y = 4 := by
    norm_num [radius,y,lat,sq,dot,cart,Real.sqrt_eq_iff_mul_self_eq]
  have hl := ((H (box 0 4) ⟨0,center_mem _ _⟩).2.2 v hv hn 0 y (by rw [hr]; norm_num)).1
  have hu := position_at_scale (Λ := box 0 4) (x := 0) (y := y) hw hb hv hn 1
    (Or.inr ⟨fun z hz => by simpa [show (2:ℝ)*2 = 4 by norm_num] using box_out 0 z 4 hz,by norm_num [hr]⟩)
  have h := hl.trans hu
  rw [hr,rpow_def_of_pos (by norm_num : (0:ℝ) < 2+4),exp_le_exp] at h
  norm_num at h
  field_simp at h
  have hg := log_le_sub_one_of_pos (show (0:ℝ) < 6 by norm_num)
  nlinarith

end Infinite
end Orientation

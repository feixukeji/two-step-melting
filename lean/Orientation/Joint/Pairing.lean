import Orientation.Joint.TestGeometry

/-! Align the linear part with the nonzero inner charge. -/
noncomputable section
open Real Finset
open scoped Classical
namespace Orientation.Joint

def gradientSlope (v : V) : Slope where
  toFun x := dot v (lat x)
  map_zero' := by simp [dot]
  map_add' x y := by simp [dot]; ring

lemma slope_exact (v : V) : onSlope (gradientSlope v) = J v := by
  have h : (√3:ℝ) ≠ 0 := by positivity
  ext <;> simp [onSlope,planeGrad,gradientSlope,dot,J,lat,a,b,cart]
  field_simp
  ring

lemma lat_length (x : T) : √(sq (lat x)) ≤ 2 * ‖x‖ := by
  have h := radius_box x 0
  have hn : (boxDist x 0:ℝ) = ‖x‖ := by simp [boxDist,Prod.norm_def,Int.norm_eq_abs]
  simpa [radius,hn] using h

lemma norm_slope {v : V} (hv : sq v = 1) (x : T) : |gradientSlope v x| ≤ 2*‖x‖ := by
  apply le_trans _ (lat_length x)
  rw [← sqrt_sq_eq_abs]
  apply sqrt_le_sqrt
  exact (sq_dot_le _ _).trans_eq (by rw [hv,one_mul])

theorem align {q : T} (hq : q ≠ 0) :
    ∃ l : Slope, (∀ x, |l x| ≤ 2*‖x‖) ∧ 1 ≤ dot (onSlope l) (lat q) := by
  let u := lat q
  let m := √(sq u)
  have h₁ : 1 ≤ sq u := lattice_gap hq
  have hm : 1 ≤ m := by unfold m; exact one_le_sqrt.mpr h₁
  have hp : 0 < m := by linarith
  have ht : m^2 = sq u := sq_sqrt (sq_nonneg' _)
  let v : V := (u.2/m, -u.1/m)
  have hv : sq v = 1 := by
    change u.2/m * (u.2/m) + -u.1/m * (-u.1/m) = 1
    field_simp
    unfold sq dot at ht
    linarith only [ht]
  refine ⟨gradientSlope v,norm_slope hv,?_⟩
  rw [slope_exact]
  apply hm.trans_eq
  change m = -(-u.1/m) * u.1 + u.2/m * u.2
  field_simp
  unfold sq dot at ht
  linarith only [ht]

lemma sum_work (v : V) (S : Finset Face) (q : Charges) :
    ∑ f ∈ S, dot v (lat (q f)) = dot v (lat (∑ f ∈ S, q f)) := by
  have he : lat (∑ f ∈ S, q f) = ∑ f ∈ S, lat (q f) := map_sum latticeMap _ _
  rw [he]
  simp [dot,Prod.fst_sum,Prod.snd_sum,mul_sum,sum_add_distrib]

variable {k t : ℕ} {B : Finset Block} {F : Finset Face} {b c : Block} {p q : Face}
  {l : Slope} {w : Jet}

lemma testShape.near_field (h : testShape B b t p l w) (hd : dist q.1 p.1 ≤ innerR t) :
    fieldOf w q = onSlope l := by
  apply field_flat (v := affineJet p.1 0 l) (flat_affine _ _ _)
  exact fun x hx => h.2.1 _ (by linarith [dist_triangle x q.1 p.1,inner_ge_real t])

lemma testShape.far_field (h : testShape B b t p l w) (hd : 22*innerR t ≤ dist q.1 p.1) :
    fieldOf w q = 0 := by
  rw [field_flat (v := 0) flat_zero (fun x hx => h.2.2 x (by
    linarith [dist_triangle_left q.1 p.1 x,inner_ge_real t]))]
  simp [onSlope,J,planeGrad]

lemma sum_support (hs : sound F b) (φ : Face → V) :
    ∑ f ∈ F, dot (φ f) (lat (b.q f)) = ∑ f ∈ b.S, dot (φ f) (lat (b.q f)) :=
  (sum_subset hs.2.1 fun f _ hf => by simp [hs.2.2.1 f hf,dot]).symm

lemma own_work (hs : sound F b) (hp : chosen k b t p) (h : testShape B b t p l w) :
    ∑ f ∈ F, dot (fieldOf w f) (lat (b.q f)) =
      dot (onSlope l) (lat (∑ f ∈ innerSet b.S t p, b.q f)) := by
  rw [sum_support hs,← sum_work]
  apply Eq.trans (sum_subset (f := fun f => dot (fieldOf w f) (lat (b.q f)))
    (show innerSet b.S t p ⊆ b.S from filter_subset _ _) ?_).symm
  · apply sum_congr rfl
    intro f hf
    have hh : dist f.1 p.1 ≤ innerR t := by
      rw [dist_comm,← sep_dist]
      exact Nat.cast_le.mpr (mem_filter.mp hf).2
    rw [h.near_field hh]
  intro f hf hn
  have hh : outerR k t < sep p f := by
    by_contra! he
    exact hn (mem_filter.mpr ⟨hf,(mem_filter.mp hp.2).2 f hf he⟩)
  have hu : 22*(innerR t:ℝ) ≤ dist f.1 p.1 := by
    rw [dist_comm,← sep_dist]
    exact_mod_cast (show 22*innerR t ≤ sep p f by have := radii k t; omega)
  simp [h.far_field hu,dot]

lemma other_work (hk : wide k) (hs : separated k B) (hb : b ∈ B) (hc : c ∈ B)
    (hn : b ≠ c) (hr : sound F c) (hz : neutral F c)
    (hp : chosen k b t p) (h : testShape B b t p l w) :
    ∑ f ∈ F, dot (fieldOf w f) (lat (c.q f)) = 0 := by
  rw [sum_support hr]
  by_cases hx : c ∈ obstacles B b t p
  · obtain ⟨v,hv,h'⟩ := h.1 c hx
    have he (f : Face) (hf : f ∈ c.S) : fieldOf w f = onSlope (v 0).2 := by
      apply field_flat hv
      intro x hh
      apply h'
      linarith [hr.diameter hf,size_ge c,dist_triangle x f.1 (site c)]
    rw [sum_congr rfl (g := fun f => dot (onSlope (v 0).2) (lat (c.q f)))
      (by intro f hf; rw [he f hf]),sum_work,hr.sum,show ∑ f ∈ F, c.q f = 0 from hz]
    simp [dot]
  · apply sum_eq_zero
    intro f hf
    have hu : 22*(innerR t:ℝ) ≤ dist f.1 p.1 :=
      le_of_not_ge fun h' => hx (obstructed hk hs hb hc hn hr hp hf h')
    simp [h.far_field hu,dot]

end Orientation.Joint

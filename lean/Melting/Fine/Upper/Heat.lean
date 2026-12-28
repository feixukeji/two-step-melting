import Melting.Fine.Lower.Heat
import Melting.HotFlow

/-! A sharp shell estimate by comparison with the continuum heat
integral, using disjoint unit cells in lattice coordinates. -/
noncomputable section
open Orientation Real MeasureTheory Finset
open Melting.Fine.Lower (area_pos area_sq heat heat_int heat_mass Q)
namespace Melting.Fine.Upper

def tile (z y : T) : Set V :=
  Set.Ico ((y.1:ℝ)-z.1) ((y.1:ℝ)-z.1+1) ×ˢ Set.Ico ((z.2:ℝ)-y.2) ((z.2:ℝ)-y.2+1)

lemma tile_meas (z y) : MeasurableSet (tile z y) := measurableSet_Ico.prod measurableSet_Ico
lemma tile_area (z y) : volume (tile z y) = 1 := by
  rw [show (volume : Measure V) = volume.prod volume from rfl,tile,Measure.prod_prod]
  simp [Real.volume_Ico]
lemma tile_disjoint (z : T) (D : Finset T) :
    Set.Pairwise ↑D (Function.onFun Disjoint (tile z)) := by
  intro x _ y _ hn
  apply Set.disjoint_left.mpr
  intro k hx hy
  have he (v : T) (hv : k ∈ tile z v) : ⌊k.1⌋ = v.1-z.1 ∧ ⌊k.2⌋ = z.2-v.2 := by
    constructor <;> rw [Int.floor_eq_iff,Int.cast_sub]
    · exact hv.1
    · exact hv.2
  apply hn
  have hh := he x hx
  have ht := he y hy
  ext <;> omega

lemma radius_sq (x y : T) : radius x y ^ 2 = Orientation.sq (lat x-lat y) := by
  rw [radius,Real.sq_sqrt (sq_nonneg' _)]
lemma radius_nn (x y : T) : 0 ≤ radius x y := sqrt_nonneg _
lemma radius_symm (x y : T) : radius x y = radius y x := by
  simp [radius,Orientation.sq,dot]; congr 1; ring

lemma tile_bound_Q (z y : T) {k : V} (hk : k ∈ tile z y) : Lower.Q k ≤ (radius z y+2)^2 := by
  let u := lat y-lat z
  let a := k.1-((y.1:ℝ)-z.1)
  let b := k.2-((z.2:ℝ)-y.2)
  let v := cart (a,-b)
  have ha : 0 ≤ a ∧ a ≤ 1 := by unfold a; constructor <;> linarith [hk.1.1,hk.1.2]
  have hb : 0 ≤ b ∧ b ≤ 1 := by unfold b; constructor <;> linarith [hk.2.1,hk.2.2]
  have he : Lower.Q k = Orientation.sq (u+v) := by
    have ht : u+v = cart (k.1,-k.2) := by
      ext <;> simp [u,v,a,b,cart,lat] <;> ring
    rw [ht]
    simp [Lower.Q,Orientation.sq,dot,cart]
    linear_combination -(k.2^2/4) * (sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
  have hv : Orientation.sq v ≤ 4 := by
    have ht : Orientation.sq v = a^2+b^2-a*b := by
      simp [v,cart,Orientation.sq,dot]
      linear_combination b^2/4 * (sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
    rw [ht]; nlinarith [ha.1,hb.1,ha.2,hb.2]
  have hu : Orientation.sq u = radius z y^2 := by rw [radius_symm,radius_sq]
  have hc : dot u v ≤ 2*radius z y := by
    apply le_of_sq_le_sq _ (by have := radius_nn z y; positivity)
    have hh : dot u v ^2 ≤ Orientation.sq u * Orientation.sq v := by
      simp [Orientation.sq,dot]; linarith only [sq_nonneg (u.1*v.2-u.2*v.1)]
    rw [hu] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hv (sq_nonneg (radius z y))]
  rw [he]
  simp only [Orientation.sq,dot,Prod.fst_add,Prod.snd_add] at hu hv hc ⊢
  linarith only [hu,hv,hc]

lemma sum_heat (z : T) (D : Finset T) {t : ℝ} (ht : 0 < t) :
    ∑ y ∈ D, exp (-t*(radius z y+2)^2) ≤ π / area * t⁻¹ := by
  rw [← heat_mass ht]
  apply le_trans _ (setIntegral_le_integral (s := ⋃ y ∈ D, tile z y) (heat_int ht)
    (.of_forall fun _ => exp_nonneg _))
  rw [integral_biUnion_finset D (fun i _ => tile_meas z i) (tile_disjoint z D)
    (fun _ _ => (heat_int ht).integrableOn)]
  apply sum_le_sum
  intro y _
  have hi : IntegrableOn (fun _ : V => exp (-t*(radius z y+2)^2)) (tile z y) :=
    integrableOn_const (by simp [tile_area])
  have he := setIntegral_mono_on hi (heat_int ht).integrableOn (tile_meas z y) (fun k hk =>
    exp_monotone (mul_le_mul_of_nonpos_left (tile_bound_Q z y hk) (neg_nonpos.mpr ht.le)))
  simpa [Measure.real,tile_area] using he

def window (s r : ℝ) := (exp (-exp (-2*s)*(r+2)^2) - exp (-(r+2)^2)) / (r+2)^2

lemma window_sum (z : T) (D : Finset T) {s : ℝ} (hs : 0 ≤ s) :
    ∑ y ∈ D, window s (radius z y) ≤ 2*π/area * s := by
  let l := exp (-2*s)
  have hl : 0 < l := exp_pos _
  have hu : l ≤ 1 := exp_le_one_iff.mpr (by linarith)
  let f := fun y (t : ℝ) => exp (-t*(radius z y+2)^2)
  have hi (y) : IntegrableOn (f y) (Set.Ioc l 1) :=
    ((show Continuous (f y) by unfold f; fun_prop).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have he (y) : window s (radius z y) = ∫ t in Set.Ioc l 1, f y t := by
    have hp : 0 < (radius z y + 2)^2 := by have := radius_nn z y; positivity
    unfold f
    simp_rw [show ∀ t : ℝ, -t*(radius z y+2)^2 = -(radius z y+2)^2*t by intro t; ring]
    rw [← intervalIntegral.integral_of_le hu,
      intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr hp.ne'),
      integral_exp,smul_eq_mul,mul_one,window]
    unfold l
    rw [inv_neg,mul_comm (-exp _),neg_mul,mul_neg]; ring
  have hj : IntegrableOn (fun t => t⁻¹) (Set.Ioc l 1) := by
    apply IntegrableOn.mono_set _ Set.Ioc_subset_Icc_self
    exact (continuousOn_id.inv₀ (fun t h => ne_of_gt (hl.trans_le h.1))).integrableOn_compact
      isCompact_Icc
  simp_rw [he]
  rw [← integral_finsetSum D (fun i _ => hi i)]
  apply le_trans (integral_mono_ae (integrable_finsetSum D (fun i _ => hi i))
    (hj.const_mul (π/area)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact sum_heat z D (hl.trans ht.1)))
  rw [integral_const_mul,← intervalIntegral.integral_of_le hu,integral_inv_of_pos hl one_pos,
    one_div,log_inv,show log l = -2*s from log_exp _]
  exact le_of_eq (by ring)

end Melting.Fine.Upper

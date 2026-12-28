import Melting.Fine.Position.Period
import Melting.Upper.Site

/-! Expansion on the original displacement cell. Translating a separated
set by half a character period cancels its contribution to the numerator. -/
noncomputable section
open Orientation Real MeasureTheory Finset
namespace Melting.Fine.Pos

variable {Λ : Region} {r : ℝ} {v : V} {x y : T}

def offset (z : Disp Λ) (e : Edge) := zeroExtend z (tail e) - zeroExtend z (head e)
def obs (v : V) (x y : T) (z : Disp Λ) :=
  cos (dot v (cart (zeroExtend z x) - cart (zeroExtend z y)))

lemma obs_eq (v : V) (x y : T) (p : Sample Λ) :
    Orientation.position v x y (fill Λ 0 p) = obs v x y p.2 := rfl

lemma obs_symm (v : V) (x y : T) (z : Disp Λ) : obs v y x z = obs v x y z := by
  unfold obs
  rw [← cos_neg (dot v (cart (zeroExtend z x) - cart (zeroExtend z y)))]
  congr 1; simp [dot]; ring

lemma obs_meas (v : V) (x y : T) : Measurable (obs (Λ := Λ) v x y) := by
  have h (i : T) : Measurable (fun z : Disp Λ => zeroExtend z i) := by
    unfold zeroExtend; split <;> fun_prop
  unfold obs dot cart
  fun_prop

def term (r : ℝ) (D : Finset Edge) (z : Disp Λ) :=
  ∏ e ∈ D, remainder r (offset z e)

def product (r : ℝ) (z : Disp Λ) :=
  ∏ e ∈ edges Λ, (1 + remainder r (offset z e))

lemma expand (r : ℝ) (z : Disp Λ) :
    product r z = ∑ D ∈ (edges Λ).powerset, term r D z :=
  prod_one_add (f := fun e => remainder r (offset z e)) _

lemma term_nonneg (hr : 0 < r) (hu : r ≤ cutoff) (D : Finset Edge) (z : Disp Λ) :
    0 ≤ term r D z := prod_nonneg fun _ _ => (bond_bounds hr hu _).1

lemma term_int (hr : 0 < r) (hu : r ≤ cutoff) (D : Finset Edge) :
    IntegrableOn (term r D) (cell Λ) := by
  have hm : Measurable (term (Λ := Λ) r D) := by
    apply Finset.measurable_fun_prod
    intro e _
    have he : Measurable (fun z : Disp Λ => offset z e) := by
      unfold offset zeroExtend; split_ifs <;> fun_prop
    exact ((((theta_meas r).comp he.fst).mul
      ((theta_meas r).comp he.snd)).div_const _).sub_const _
  apply Integrable.of_bound hm.aestronglyMeasurable ((activity (rate r)) ^ D.card)
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (term_nonneg hr hu _ _),term,← prod_const]
  exact prod_le_prod₀ (fun _ _ => (bond_bounds hr hu _).1)
    (fun _ _ => (bond_bounds hr hu _).2)

lemma product_int (hr : 0 < r) (hu : r ≤ cutoff) :
    IntegrableOn (product r) (cell Λ) := by
  rw [show product (Λ := Λ) r = fun z => ∑ D ∈ (edges Λ).powerset, term r D z
    from funext (expand _)]
  exact integrable_finsetSum _ (fun D _ => term_int hr hu D)

lemma insertion_int (hr : 0 < r) (hu : r ≤ cutoff) (D : Finset Edge) :
    IntegrableOn (fun z => term r D z * obs v x y z) (cell Λ) := by
  have hi := term_int (Λ := Λ) hr hu D
  refine hi.norm.mono' (hi.aestronglyMeasurable.mul (obs_meas v x y).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

lemma extend_sum (a z : Disp Λ) (i : T) :
    zeroExtend (a+z) i = zeroExtend a i + zeroExtend z i := by
  unfold zeroExtend; split <;> simp

lemma offset_add (a z : Disp Λ) (e : Edge) :
    offset (a+z) e = offset a e + offset z e := by
  simp only [offset,extend_sum]; abel

lemma term_periodic (r : ℝ) (D : Finset Edge) (m : SiteShift Λ) (z : Disp Λ) :
    term r D (Upper.lifts Λ m + z) = term r D z := by
  have he (i : T) : zeroExtend (Upper.lifts Λ m) i = Upper.vec (zeroExtend m i) := by
    unfold zeroExtend; split
    · rfl
    · simp [Upper.vec]; rfl
  apply prod_congr rfl
  intro e _
  have ht : offset (Upper.lifts Λ m) e =
      Upper.vec (zeroExtend m (tail e) - zeroExtend m (head e)) := by
    simp [offset,he,Upper.vec]
  rw [offset_add,ht,add_comm]
  simp only [remainder,Prod.fst_add,Prod.snd_add,Upper.vec,theta_periodic]

lemma shift_integral (hv : Wave v) (D : Finset Edge) (a : Disp Λ) :
    (∫ z in cell Λ, term r D (a+z) * obs v x y (a+z)) =
    ∫ z in cell Λ, term r D z * obs v x y z := by
  let f := fun z : Disp Λ => term r D z * obs v x y z
  have hf : Upper.PeriodicSites (fun z => (f z : ℂ)) := by
    intro m z
    have he : obs v x y (Upper.lifts Λ m + z) = obs v x y z :=
      gauge_position hv.1 x y m (0,z)
    dsimp only [f]; rw [term_periodic,he]
  have hh := Upper.site_shift hf a
  rw [integral_complex_ofReal,integral_complex_ofReal] at hh
  exact Complex.ofReal_injective hh

lemma reach_of_nonzero (hv : Wave v) {D : Finset Edge}
    (hn : (∫ z in cell Λ, term r D z * obs v x y z) ≠ 0) : Hot.Reaches Λ x y D := by
  classical
  intro S hs hx hy
  by_contra! h
  let t := latticeCoords ((π / Orientation.sq v) • v)
  let a : Disp Λ := fun i => if i.val ∈ S then t else 0
  have he (i : T) : zeroExtend a i = if i ∈ S then t else 0 := by
    by_cases hi : i ∈ Λ
    · simp [a,zeroExtend,hi]
    · simp [zeroExtend,hi,mt (@hs i) hi]
  have ht (z : Disp Λ) : term r D (a+z) = term r D z := by
    apply prod_congr rfl
    intro e hd
    have hh : tail e ∈ S ↔ head e ∈ S := not_not.mp (h e hd)
    rw [offset_add,show offset a e = 0 by simp [offset,he,hh],zero_add]
  have hp : dot v (cart t) = π := by
    have hne : Orientation.sq v ≠ 0 := fun hh => hv.2 (sq_eq_zero.mp hh)
    unfold t
    rw [cart_latticeCoords]
    calc
      _ = (π / Orientation.sq v) * Orientation.sq v := by simp [dot,Orientation.sq]; ring
      _ = π := div_mul_cancel₀ _ hne
  have ho (z : Disp Λ) : obs v x y (a+z) = -obs v x y z := by
    unfold obs
    rw [extend_sum,extend_sum,he,he,ite_eq_left hx,ite_eq_right hy,zero_add,← cos_add_pi,← hp]
    congr 1; simp [dot,cart]; ring
  have hh := shift_integral (x := x) (y := y) (r := r) hv D a
  simp_rw [ht,ho,mul_neg,integral_neg] at hh
  exact hn (neg_eq_self.mp hh)

lemma survives_of_nonzero (hv : Wave v) {D : Finset Edge}
    (hn : (∫ z in cell Λ, term r D z * obs v x y z) ≠ 0) : survives Λ x y D := by
  refine ⟨reach_of_nonzero hv hn,reach_of_nonzero (r := r) hv ?_⟩
  simp_rw [obs_symm v x y]
  exact hn

theorem torus_bound (hr : 0 < r) (hu : r ≤ cutoff) (hv : Wave v) :
    (∫ z in cell Λ, product r z * obs v x y z) ≤
      upper (rate r) Λ x y * ∫ z in cell Λ, product r z := by
  classical
  let I := (edges Λ).powerset.filter (survives Λ x y)
  have hi (D) (_ : D ∈ (edges Λ).powerset) :
      IntegrableOn (fun z => term r D z * obs v x y z) (cell Λ) := insertion_int hr hu D
  have he : (∫ z in cell Λ, product r z * obs v x y z) =
      ∑ D ∈ I, ∫ z in cell Λ, term r D z * obs v x y z := by
    simp_rw [expand,sum_mul]
    rw [integral_finsetSum _ hi]
    symm
    exact sum_subset (filter_subset _ _) fun _ hd hn =>
      by_contra fun he => hn (mem_filter.mpr ⟨hd,survives_of_nonzero hv he⟩)
  rw [he,← integral_finsetSum I (fun D _ => insertion_int hr hu D),← integral_const_mul]
  apply integral_mono (integrable_finsetSum I fun D _ => insertion_int hr hu D)
    ((product_int hr hu).const_mul _)
  intro z
  apply le_trans (sum_le_sum fun D _ => mul_le_of_le_one_right
    (term_nonneg hr hu D z) (show obs v x y z ≤ 1 from cos_le_one _))
  exact support_bound (rate_pos hr).le (fun e => remainder r (offset z e))
    (fun e => (bond_bounds hr hu _).1) (fun e => (bond_bounds hr hu _).2) I
    (fun _ hd => ⟨mem_powerset.mp (mem_filter.mp hd).1,(mem_filter.mp hd).2⟩)

end Melting.Fine.Pos

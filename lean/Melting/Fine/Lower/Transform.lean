import Melting.Fine.Lower.Symbol

/-! Parseval and coefficient extraction for finite lattice fields. The
support convention allows reading a coefficient outside the summation set. -/
noncomputable section
open Orientation Orientation.Infinite Real MeasureTheory Finset
namespace Melting.Fine.Lower

def mass := (2*π)^2
lemma mass_pos : 0 < mass := by unfold mass; positivity

def hat (S : Region) (f : T → ℝ) (k : V) : ℂ := ∑ x ∈ S, chi k x * f x

def covers (S : Region) (f : T → ℝ) := ∀ x ∉ S, f x = 0

lemma int_bz {E : Type} [NormedAddCommGroup E] {f : V → E} (h : Continuous f) :
    IntegrableOn f bz :=
  (h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

variable {S : Region} {f : T → ℝ}

lemma hat_cont (S : Region) (f : T → ℝ) : Continuous (hat S f) :=
  continuous_finsetSum _ fun x _ => (chi_cont x).mul continuous_const

lemma hat_sq_int (S : Region) (f : T → ℝ) :
    IntegrableOn (fun k => ‖hat S f k‖^2) bz := int_bz ((hat_cont _ _).norm.pow 2)

lemma hat_shift (k : V) (d : T) (hf : covers S f) (hd : covers S (fun x => f (x+d))) :
    hat S (fun x => f (x+d)) k = phase (-dot k (d.1,d.2)) * hat S f k := by
  let g := fun x => chi k x * (f x : ℂ)
  have h₁ : Function.support g ⊆ ↑S := fun x hx => by_contra fun h => hx (by simp [g,hf x h])
  have h₂ : Function.support (fun x => g (x+d)) ⊆ ↑S :=
    fun x hx => by_contra fun h => hx (by simp [g,hd x h])
  have he : (∑ x ∈ S, g (x+d)) = ∑ x ∈ S, g x := by
    rw [← finsum_eq_sum_of_support_subset _ h₂,← finsum_eq_sum_of_support_subset _ h₁]
    exact finsum_comp_equiv (Equiv.addRight d) (f := g)
  change _ = _ * ∑ x ∈ S, g x
  rw [← he,mul_sum,hat]
  apply sum_congr rfl
  intro x _
  dsimp only [g]
  rw [← mul_assoc,phase_neg,show star (phase (dot k (d.1,d.2))) = star (chi k d) from rfl,
    mul_comm _ (chi k (x+d)),← chi_sub,add_sub_cancel_right]

lemma inverse (hf : covers S f) (x : T) :
    (∫ k in bz, star (chi k x) * hat S f k) = (mass:ℂ) * f x := by
  have hi (y : T) : IntegrableOn (fun k => star (chi k x) * (chi k y * f y)) bz :=
    int_bz ((chi_cont x).star.mul ((chi_cont y).mul continuous_const))
  simp_rw [hat,mul_sum]
  rw [integral_finsetSum S (fun y _ => hi y)]
  simp only [chi_orth,sum_ite_eq']
  by_cases hx : x ∈ S
  · simp [hx,mass]
  · simp [hx,hf x hx]

lemma parseval (hf : covers S f) :
    (∫ k in bz, ‖hat S f k‖^2) = mass * ∑ x ∈ S, f x ^ 2 := by
  let G := fun x k => (f x : ℂ) * (star (chi k x) * hat S f k)
  have hi (x) : IntegrableOn (G x) bz :=
    int_bz (continuous_const.mul ((chi_cont x).star.mul (hat_cont S f)))
  have he (k) : (↑(‖hat S f k‖^2) : ℂ) = ∑ x ∈ S, G x k := by
    rw [Complex.sq_norm,← Complex.mul_conj,← Complex.star_def,mul_comm]
    conv_lhs => enter [1,1]; rw [hat]
    rw [star_sum,sum_mul]
    exact sum_congr rfl fun x _ => by simp [G]; ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
  simp_rw [he]
  rw [integral_finsetSum S (fun x _ => hi x)]
  apply sum_congr rfl
  intro x _
  dsimp only [G]
  rw [integral_const_mul,inverse hf,Complex.ofReal_pow]
  ring

def test (S : Region) (f : T → ℝ) (x y : T) (k : V) := ‖chi k x - chi k y‖ * ‖hat S f k‖

lemma test_int (S : Region) (f : T → ℝ) (x y : T) : IntegrableOn (test S f x y) bz :=
  int_bz (((chi_cont x).sub (chi_cont y)).norm.mul (hat_cont S f).norm)

lemma diff_bound (hf : covers S f) (x y : T) :
    mass * |f x - f y| ≤ ∫ k in bz, test S f x y k := by
  let G := fun k => star (chi k x - chi k y) * hat S f k
  have hi (x) : IntegrableOn (fun k => star (chi k x) * hat S f k) bz :=
    int_bz ((chi_cont x).star.mul (hat_cont S f))
  have he : (∫ k in bz, G k) = (mass:ℂ) * ↑(f x - f y) := by
    simp only [G,star_sub,sub_mul]
    rw [integral_sub (hi x) (hi y),inverse hf,inverse hf,Complex.ofReal_sub,mul_sub]
  have h := norm_integral_le_integral_norm (μ := volume.restrict bz) G
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos mass_pos,
    Complex.norm_real,Real.norm_eq_abs] at h
  simpa only [G,norm_mul,norm_star,test] using h

end Melting.Fine.Lower

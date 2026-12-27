import Melting.Model

/-! Two-copy positivity on a group integrated on a fundamental domain.
The averaging ratio is constant on every coset of twice the group.
No determinant or enumeration of the parity classes is required. -/
noncomputable section
open MeasureTheory Function Filter Real
namespace Melting

variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] {μ : Measure G} {Γ : AddSubgroup G}

structure CellLaw (μ : Measure G) (Γ : AddSubgroup G) : Prop where
  shift : ∀ f : G → ℝ, (∀ m ∈ Γ, ∀ x, f (m+x) = f x) →
    ∀ a, (∫ x, f (a+x) ∂μ) = ∫ x, f x ∂μ
  shiftInt : ∀ f : G → ℝ, (∀ m ∈ Γ, ∀ x, f (m+x) = f x) →
    ∀ a, Integrable f μ → Integrable (fun x => f (a+x)) μ
  inv : ∀ f : G → ℝ, (∀ m ∈ Γ, ∀ x, f (m+x) = f x) →
    (∫ x, f (-x) ∂μ) = ∫ x, f x ∂μ

lemma reference_law (Λ : Orientation.Region) :
    CellLaw (Orientation.reference Λ) (Orientation.gauge Λ).range := by
  refine ⟨fun f h => Orientation.shift_integral f (fun m => h _ ⟨m,rfl⟩),
    fun f h => Orientation.shift_integrable f (fun m => h _ ⟨m,rfl⟩),
    fun f h => Orientation.gauge_inversion f (fun m => h _ ⟨m,rfl⟩)⟩

variable [SFinite μ]

lemma shear (h : CellLaw μ Γ) (D : G → G → ℝ) (hm : Measurable (uncurry D))
    (hg : ∀ y m, m ∈ Γ → ∀ x, D (m+x) y = D x y)
    (hi : Integrable (uncurry D) (μ.prod μ)) :
    Integrable (uncurry fun x y => D (y+x) y) (μ.prod μ) ∧
    (∫ x, ∫ y, D (y+x) y ∂μ ∂μ) = ∫ x, ∫ y, D x y ∂μ ∂μ := by
  have ht : Integrable (uncurry fun x y => D (y+x) y) (μ.prod μ) := by
    refine (integrable_prod_iff' (hm.comp
      ((measurable_snd.add measurable_fst).prodMk measurable_snd)).aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [hi.prod_left_ae] with y hy
      exact h.shiftInt (fun x => D x y) (hg y) y hy
    · refine hi.integral_norm_prod_right.congr (Eventually.of_forall fun y => ?_)
      exact (h.shift (fun x => ‖D x y‖) (fun m hg' x => by rw [hg y m hg' x]) y).symm
  refine ⟨ht,?_⟩
  rw [integral_integral_swap ht,integral_integral_swap hi]
  exact integral_congr_ae (Eventually.of_forall fun y => h.shift (fun x => D x y) (hg y) y)

theorem two_copy (h : CellLaw μ Γ) (R : G → ℝ) (hm : Measurable R)
    (hp : ∀ m ∈ Γ, ∀ x, R (m+m+x) = R x)
    (hg : ∀ m ∈ Γ, ∀ x y, R (m+x) * R (m+y) = R x * R y)
    (hi : Integrable (uncurry fun x y => R (x+y) * R (x-y)) (μ.prod μ)) :
    0 ≤ ∫ x, ∫ y, R (x+y) * R (x-y) ∂μ ∂μ := by
  let D := fun x y => R (x+y) * R (x-y)
  have hD : Measurable (uncurry D) :=
    (hm.comp (measurable_fst.add measurable_snd)).mul (hm.comp (measurable_fst.sub measurable_snd))
  obtain ⟨ht,he⟩ := shear h D hD (fun y m hγ x => by
    unfold D; rw [add_assoc,add_sub_assoc,hg _ hγ]) hi
  let f := fun x y => R (y+y+x)
  have hf : Measurable (uncurry f) := hm.comp ((measurable_snd.add measurable_snd).add measurable_fst)
  have hper (x m) (hγ : m ∈ Γ) (y) : f x (m+y) = f x y := by
    dsimp [f]
    rw [show m+y+(m+y)+x=m+m+(y+y+x) by abel,hp m hγ]
  let S := fun x => ∫ y, f x y ∂μ
  let K := fun x => ∫ y, |f x y| ∂μ
  let A := fun x => S x / K x
  have hA : Measurable A :=
    (hf.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.div
      ((continuous_abs.measurable.comp hf).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hs (x) : |S x| ≤ K x := abs_integral_le_integral_abs
  have ha (x) : |A x| ≤ 1 := by
    have hn := (abs_nonneg _).trans (hs x)
    rcases hn.eq_or_lt with h₀|h₀
    · simp [A,← h₀]
    · unfold A; rw [abs_div,abs_of_pos h₀,div_le_one h₀]
      exact hs x
  have hk (x) : K x * A x = S x := by
    by_cases hz : K x = 0
    · have h₀ := hs x
      rw [hz] at h₀
      rw [hz,zero_mul,(abs_nonpos_iff.mp h₀)]
    · exact mul_div_cancel₀ _ hz
  have hat (x y) : A (y+y+x) = A x := by
    have ht' (z) : f (y+y+x) z = f x (y+z) := by
      dsimp [f]; congr 1; abel
    have hs' : S (y+y+x) = S x := by
      unfold S; simp_rw [ht']; exact h.shift (f x) (hper x) y
    have hk' : K (y+y+x) = K x := by
      unfold K; simp_rw [ht']
      exact h.shift (fun z => |f x z|) (fun m hγ z => by rw [hper x m hγ z]) y
    unfold A; rw [hs',hk']
  have hab (m) (hγ : m ∈ Γ) (x) : |R (m+x)| = |R x| := by
    have hh := hg m hγ x x
    rw [← pow_two,← pow_two] at hh
    simpa only [Real.sqrt_sq_eq_abs] using congrArg Real.sqrt hh
  have hRA (m) (hγ : m ∈ Γ) (x z) : R (m+z) * A (m+x) = R z * A x := by
    have hk' : K (m+x) = K x := by
      unfold K f
      exact integral_congr_ae (Eventually.of_forall fun y => by
        dsimp only; rw [add_left_comm,hab m hγ])
    unfold A
    rw [hk',← mul_div_assoc,← mul_div_assoc]
    unfold S f
    rw [← integral_const_mul,← integral_const_mul]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [add_left_comm (y+y),hg m hγ])
  let U := fun x y => R x * |f x y| * A x
  let W := fun x y => f x y * |R x| * A x
  have hdu (x y) : D (y+x) y = f x y * R x := by
    unfold D f; rw [add_right_comm,add_sub_cancel_left]
  have hb (x y) : |U x y| ≤ ‖D (y+x) y‖ ∧ |W x y| ≤ ‖D (y+x) y‖ := by
    simp only [U,W,hdu,Real.norm_eq_abs,abs_mul,abs_abs]
    rw [mul_comm |R x|]
    exact ⟨mul_le_of_le_one_right (by positivity) (ha x),mul_le_of_le_one_right (by positivity) (ha x)⟩
  have hiU : Integrable (uncurry U) (μ.prod μ) :=
    ht.norm.mono' (((hm.comp measurable_fst).mul (continuous_abs.measurable.comp hf)).mul
      (hA.comp measurable_fst)).aestronglyMeasurable (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact (hb z.1 z.2).1)
  have hiW : Integrable (uncurry W) (μ.prod μ) :=
    ht.norm.mono' ((hf.mul (continuous_abs.measurable.comp (hm.comp measurable_fst))).mul
      (hA.comp measurable_fst)).aestronglyMeasurable (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact (hb z.1 z.2).2)
  have tr (y) : (∫ x, U x (-y) ∂μ) = ∫ x, W x y ∂μ := by
    have hw (m) (hγ : m ∈ Γ) (x) : W (m+x) y = W x y := by
      unfold W f
      rw [add_left_comm,hab m hγ,mul_right_comm,hRA m hγ,mul_right_comm]
    have ht' (x) : U x (-y) = W (-y + -y + x) y := by
      simp only [U,W,f,hat x (-y)]
      rw [show y+y+(-y + -y + x) = x by abel]
    simp_rw [ht']
    exact h.shift (fun x => W x y) hw _
  have hEq : (∫ x, ∫ y, U x y ∂μ ∂μ) = ∫ x, ∫ y, W x y ∂μ ∂μ := by
    rw [integral_integral_swap hiU, integral_integral_swap hiW]
    rw [← h.inv (fun y => ∫ x, U x y ∂μ) (fun m hγ y => by simp only [U,hper _ m hγ])]
    simp_rw [tr]
  rw [← he]
  have eq (x) : (∫ y, D (y+x) y ∂μ) = ∫ y, U x y ∂μ := by
    simp_rw [hdu]
    unfold U
    rw [integral_mul_const,integral_mul_const,integral_const_mul,mul_assoc]
    change S x * R x = R x * (K x * A x)
    rw [hk,mul_comm]
  simp_rw [eq]
  rw [hEq]
  apply integral_nonneg
  intro x
  dsimp only [Pi.zero_apply]
  unfold W
  rw [integral_mul_const,integral_mul_const]
  change 0 ≤ S x * |R x| * A x
  rw [← hk x, mul_right_comm (K x * A x), mul_assoc (K x), ← pow_two]
  exact mul_nonneg (mul_nonneg ((abs_nonneg _).trans (hs x)) (sq_nonneg _)) (abs_nonneg _)

end Melting

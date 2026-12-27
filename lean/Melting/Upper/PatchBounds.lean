import Melting.Upper.Patch

/-! Bounds and analyticity after the site integrations. -/
noncomputable section
open Orientation Real MeasureTheory Finset
namespace Melting.Upper.Patch

variable {Λ : Region} {E F D : Type} [Fintype E] [Fintype F] [Fintype D]
  (P : Patch Λ E F D) {κ K C t : ℝ} {n : ℕ} (hk : 1 ≤ κ) (hu : κ ≤ K)

lemma continuous_link (e : Edge) : Continuous (fun z : Disp Λ => link z e) := by
  have he (x : T) : Continuous (fun z : Disp Λ => zeroExtend z x) := by
    by_cases h : x ∈ Λ
    · simp only [zeroExtend,h,↓reduceDIte]; fun_prop
    · simp only [zeroExtend,h,↓reduceDIte]; fun_prop
  exact (he _).sub (he _)

lemma measurable_value (X : E → CV) (Y : D → CV) (n : ℕ) (t : ℝ) :
    Measurable (P.value hk hu n t X Y) := by
  have ho {I : Type} (e : I → Edge) (Z : I → CV) (i : I) :
      Continuous (fun z : Disp Λ => offsetAt e z Z i) := by
    have h := continuous_link (Λ := Λ) (e i)
    exact ((Complex.continuous_ofReal.comp h.fst).prodMk
      (Complex.continuous_ofReal.comp h.snd)).sub continuous_const
  have hc (i : T) : Continuous (fun a : CV => liftHeat t a i) := by
    unfold liftHeat bell gram bil; fun_prop
  let f := fun p : (E → T) × Disp Λ =>
    covered hk hu n t (offsetAt P.cover p.2 X) P.charge (incidence P.c X) p.1
  have hm : Measurable f := by
    apply measurable_from_prod_countable_right
    intro i
    apply Continuous.measurable
    unfold f covered
    dsimp only
    exact (continuous_finsetProd _ (fun e _ =>
      ((hc (i e)).comp (ho P.cover X e)).div_const _)).mul continuous_const
  have he (j : D) : Measurable (fun z : Disp Λ => deltaEdge t (offsetAt P.select z Y j)) := by
    have h := ho P.select Y j
    have hh : Measurable (fun z : Disp Λ => thetaSum t (offsetAt P.select z Y j)) :=
      Measurable.tsum (f := fun i (z : Disp Λ) => liftHeat t (offsetAt P.select z Y j) i)
        (fun i => ((hc i).comp h).measurable)
    exact (hh.div_const _).sub measurable_const
  exact (hm.stronglyMeasurable.integral_prod_left' (μ := Measure.count)).measurable.mul
    (univ.measurable_fun_prod (fun j _ => he j))

lemma integral_bound (H : Parameters K t C n) {X : E → CV} {Y : D → CV}
    (hX : ∀ e, ‖imaginary (X e)‖ ≤ 1) (hY : ∀ j, ‖imaginary (Y j)‖ ≤ 1)
    (χ : Disp Λ → ℂ) (hχ : ∀ z, ‖χ z‖ ≤ 1) :
    ‖∫ z in cell Λ, χ z * P.value hk hu n t X Y z‖ ≤
      (activity^3)^Fintype.card F * activity^Fintype.card D := by
  have he (z : Disp Λ) (_ : z ∈ cell Λ) :
      ‖χ z * P.value hk hu n t X Y z‖ ≤ (activity^3)^Fintype.card F * activity^Fintype.card D := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ z)).trans (P.bound hk hu H hX hY z)
  simpa [Measure.real,volume_cell] using norm_setIntegral_le_of_norm_le_const
    (μ := volume) (by simp [volume_cell]) he

theorem uninserted_bound (H : Parameters K t C n) {X : E → CV} {Y : D → CV}
    (hX : ∀ e, ‖imaginary (X e)‖ ≤ 1) (hY : ∀ j, ‖imaginary (Y j)‖ ≤ 1) :
    ‖P.uninserted hk hu n t X Y‖ ≤ (activity^3)^Fintype.card F * activity^Fintype.card D := by
  simpa only [uninserted,one_mul] using P.integral_bound hk hu H hX hY
    (fun _ => 1) (fun _ => norm_one.le)

theorem insertion_bound (H : Parameters K t C n) {X : E → CV} {Y : D → CV}
    (hX : ∀ e, ‖imaginary (X e)‖ ≤ 1) (hY : ∀ j, ‖imaginary (Y j)‖ ≤ 1)
    (x : ↥Λ) (v : V) : ‖withSource x v (P.value hk hu n t X Y)‖ ≤
      (activity^3)^Fintype.card F * activity^Fintype.card D :=
  P.integral_bound hk hu H hX hY (positionFactor v x) (fun _ => (phase_norm _).le)

theorem uninserted_holo (H : Parameters K t C n) {s : Set ℂ} (hs : IsOpen s)
    (X : ℂ → E → CV) (Y : ℂ → D → CV) (hX : DifferentiableOn ℂ X s)
    (hY : DifferentiableOn ℂ Y s)
    (hx : ∀ u ∈ s, ∀ e, ‖imaginary (X u e)‖ ≤ 1)
    (hy : ∀ u ∈ s, ∀ j, ‖imaginary (Y u j)‖ ≤ 1)
    {R : ℝ} (hR : ∀ u ∈ s, ‖X u‖ ≤ R ∧ ‖Y u‖ ≤ R) :
    DifferentiableOn ℂ (fun u => P.uninserted hk hu n t (X u) (Y u)) s := by
  refine integral_holo (μ := volume.restrict (cell Λ))
    (F := fun u => P.value hk hu n t (X u) (Y u)) hs
    (fun _ => (P.measurable_value hk hu _ _ _ _).aestronglyMeasurable) ?_
    (integrable_const ((activity^3)^Fintype.card F * activity^Fintype.card D))
    (fun u h => P.bound hk hu H (hx u h) (hy u h))
  intro z
  let A := fun e => liftR (link z (P.cover e))
  let B := fun e => liftR (link z (P.select e))
  let w := fun u => offsetAt P.cover z (X u)
  let v := fun u => offsetAt P.select z (Y u)
  have hw : DifferentiableOn ℂ w s := (differentiableOn_const A).sub hX
  have hv : DifferentiableOn ℂ v s := (differentiableOn_const B).sub hY
  have hh (u) (h : u ∈ s) : ∀ e, ‖imaginary (w u e)‖ ≤ 1 :=
    fun e => (offset_imag _ _ _ _).le.trans (hx u h e)
  refine H.local_holo hk hu (R := max ‖A‖ ‖B‖ + R) P.toMarks hs w P.charge
    (fun u => incidence P.c (X u)) v hw
    ((incidence P.c).differentiable.comp_differentiableOn hX) hv
    (fun _ _ => P.compatible z _) (fun u h => (P.compatible z _).imag (hh u h)) ?_ ?_
  · intro u h e
    exact (norm_sub_le (A e) (X u e)).trans (add_le_add
      ((norm_le_pi_norm A e).trans (le_max_left _ _))
      ((norm_le_pi_norm _ _).trans (hR u h).1))
  · intro u h e
    exact (norm_sub_le (B e) (Y u e)).trans (add_le_add
      ((norm_le_pi_norm B e).trans (le_max_right _ _))
      ((norm_le_pi_norm _ _).trans (hR u h).2))

end Melting.Upper.Patch

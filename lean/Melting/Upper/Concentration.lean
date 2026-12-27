import Melting.Upper.TranslateTest

/-! Gaussian approximation of the zero fiber. The concentration argument
only needs that invariant finite-dimensional coordinates can be arbitrarily
small on a set of positive measure. -/
noncomputable section
open MeasureTheory Real Filter Metric TopologicalSpace
open scoped Topology
namespace Melting.Upper.Restrict

variable {G : Type} [AddCommGroup G] [MeasurableSpace G]
  {μ : Measure G} [NeZero μ] {Γ : AddSubgroup G}

theorem near_zero (h : CellLaw μ Γ) {X : Type} [NormedAddCommGroup X] [SecondCountableTopology X]
    (T : G →+ X) (hg : ∀ m ∈ Γ, T m = 0) {r : ℝ} (hr : 0 < r) :
    0 < μ {x | ‖T x‖ < r} := by
  by_contra! hz
  let f := fun x => if ‖T x‖ < r then (1:ℝ) else 0
  have hf : f =ᵐ[μ] 0 := by
    apply ae_iff.mpr
    exact measure_mono_null (fun x hx => by simpa [f] using hx) (le_bot_iff.mp hz)
  have hi := (integrable_zero G ℝ μ).congr hf.symm
  have hp (m) (hm : m ∈ Γ) (x) : f (m+x) = f x := by simp [f,hg _ hm]
  have ht (y : G) : ∀ᵐ x ∂μ, r ≤ ‖T (-y+x)‖ := by
    have h0 := h.shift f hp (-y)
    rw [integral_eq_zero_of_ae hf] at h0
    have ha := integral_pos_iff_support_of_nonneg
      (show 0 ≤ fun x => f (-y+x) from fun x => by dsimp [f]; split <;> norm_num)
      (h.shiftInt _ hp (-y) hi)
    rw [h0] at ha
    have he := le_of_not_gt (mt ha.mpr (lt_irrefl _))
    apply ae_iff.mpr
    exact measure_mono_null (fun x hx => by simpa [Function.mem_support,f] using hx)
      (le_bot_iff.mp he)
  let Y := Set.range T
  let _ : Nonempty Y := ⟨⟨_,0,rfl⟩⟩
  let d := denseSeq Y
  choose u hu using fun n => (d n).prop
  obtain ⟨x,hx⟩ := (ae_all_iff.mpr (fun n => ht (u n))).exists
  obtain ⟨n,hn⟩ := denseRange_iff.mp (denseRange_denseSeq Y) (⟨T x,x,rfl⟩ : Y) r hr
  change dist (T x) (d n).val < r at hn
  rw [dist_eq_norm,← hu n,sub_eq_neg_add] at hn
  exact hn.not_ge (by simpa using hx n)

omit [NeZero μ] [AddCommGroup G] in
lemma concentration {F : G → ℝ} (hi : Integrable F μ) {q : G → ℝ} (hm : Measurable q)
    {r : ℝ} (hr : 0 < r) (hf : ∀ x, q x ≤ r → F x < 0)
    (hp : 0 < μ {x | q x ≤ r/2}) :
    ¬ ∀ a : ℝ, 0 < a → Integrable (fun x => F x * exp (-a*q x)) μ ∧
      0 ≤ ∫ x, F x * exp (-a*q x) ∂μ := by
  intro h
  let s := {x | q x ≤ r/2}
  have hs : MeasurableSet s := measurableSet_le hm measurable_const
  let B := s.indicator (fun x => ‖F x‖)
  have hb : Integrable B μ := hi.norm.indicator hs
  have hI : 0 < ∫ x, B x ∂μ := by
    apply (integral_pos_iff_support_of_nonneg
      (show 0 ≤ B from fun x => Set.indicator_nonneg (fun _ _ => norm_nonneg _) _) hb).mpr
    apply hp.trans_le
    exact measure_mono fun x hx => by
      have hn := hf x ((show q x ≤ r/2 from hx).trans (by linarith))
      change B x ≠ 0
      rw [show B x = _ from Set.indicator_of_mem (show x ∈ s from hx) (fun x => ‖F x‖)]
      exact norm_ne_zero_iff.mpr hn.ne
  let c := (∫ x, ‖F x‖ ∂μ) / (∫ x, B x ∂μ) + 1
  have hc : 0 < c := by
    have hh : 0 ≤ ∫ x, ‖F x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
    unfold c; positivity
  let a := 2*c/r
  have ha : 0 < a := by unfold a; positivity
  have he : a*(r/2) = c := by unfold a; field_simp
  obtain ⟨hi',hh⟩ := h a ha
  have hu : (∫ x, exp (a*r)*(F x*exp (-a*q x)) ∂μ) ≤ ∫ x, ‖F x‖-c*B x ∂μ := by
    apply integral_mono (hi'.const_mul _) (hi.norm.sub (hb.const_mul c))
    intro x
    dsimp only [Pi.sub_apply]
    rw [mul_left_comm,← exp_add]
    by_cases hx : x ∈ s
    · have hx' : q x ≤ r/2 := hx
      have hf' := hf x (by linarith)
      have hb' : B x = ‖F x‖ := Set.indicator_of_mem hx _
      rw [hb',Real.norm_eq_abs,abs_of_neg hf']
      have he' : c ≤ exp (a*r + -a*q x) := by
        apply le_trans _ (add_one_le_exp _)
        nlinarith
      linarith [mul_le_mul_of_nonpos_left he' hf'.le]
    · rw [show B x = 0 from Set.indicator_of_notMem hx _,mul_zero,sub_zero,Real.norm_eq_abs]
      rcases le_total (q x) r with hl|hl
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (hf x hl).le (exp_nonneg _)) (abs_nonneg _)
      · exact (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_nonneg _)).trans
          (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr (by nlinarith)))
  rw [integral_const_mul,integral_sub hi.norm (hb.const_mul c),integral_const_mul] at hu
  unfold c at hu
  rw [add_mul,div_mul_cancel₀ _ hI.ne'] at hu
  linarith [mul_nonneg (exp_nonneg (a*r)) hh]

variable [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ]

theorem eval_zero (h : CellLaw μ Γ) {ι : Type} [Fintype ι] {L : ι → G →+ ℝ}
    (hl : Rows Γ L) {F : G → ℝ} (hi : Integrable F μ) (hp : Positive μ Γ F)
    (hc : F 0 < 0 → ∃ r : ℝ, 0 < r ∧ ∀ x, squares Finset.univ L x ≤ r → F x < 0) :
    0 ≤ F 0 := by
  by_contra! hn
  obtain ⟨r,hr,hf⟩ := hc hn
  let T : G →+ EuclideanSpace ℝ ι :=
    { toFun x := WithLp.toLp 2 fun i => L i x
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have he (x : G) : ‖T x‖^2 = squares Finset.univ L x := by
    rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have hg (m) (hm : m ∈ Γ) : T m = 0 := by ext i; exact hl.zero i m hm
  have h0 := near_zero h T hg (sqrt_pos.mpr (half_pos hr))
  apply concentration hi (hl.measurable Finset.univ) hr hf _
    (fun a ha => hp.squares_test hi hl ha _)
  apply h0.trans_le
  apply measure_mono
  intro x hx
  change squares _ _ x ≤ _
  rw [← he]
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hx) 2).trans_eq (sq_sqrt (half_pos hr).le)

end Melting.Upper.Restrict

import Orientation.Infinite.Tight
import Orientation.Infinite.Rotate

/-! Weak-limit estimates and assembly given the spectral bound. -/
noncomputable section
open MeasureTheory Filter Topology Real
namespace Orientation.Infinite

variable {μ : Measure State} [IsProbabilityMeasure μ]
    {w : Core} {w₀ β C c ε : ℝ} {K : Prefactor} {l : Filter ℕ} [l.NeBot]

abbrev expect (μ : Measure State) : Expectation := fun g => ∫ s, g s ∂μ

lemma cont_omega (x : T) : Continuous (omega x) := by
  have := cont_B
  unfold omega dot
  fun_prop

lemma lim_orientation (hw : admissibleCore w₀ w) (hb : 0 < β) (hc : 0 < C)
    (H : FiniteBounds w β C c ε K) (h : WeakLimit (avg w β) μ l) :
    OrientationBound (expect μ) (12*C) β := by
  intro x y
  have H' (Λ : Region) (hΛ : Λ.Nonempty) :=
    orientation_of_edge hw hb hc.le (H Λ hΛ).1 x y
  have h₁ : Continuous (orient₁ x) := by unfold orient₁; exact Real.continuous_cos.comp (continuous_const.mul (cont_omega x))
  have h₂ : Continuous (orient₂ x y) :=
    Real.continuous_cos.comp (continuous_const.mul ((cont_omega x).sub (cont_omega y)))
  have h₁' : ∀ s, |orient₁ x s| ≤ 1 := fun _ => abs_cos_le_one _
  have h₂' : ∀ s, |orient₂ x y s| ≤ 1 := fun _ => abs_cos_le_one _
  refine ⟨(lim_sq hw hb h (g := omega x)
    ⟨cont_omega x,fun _ => Controlled.rotation x,fun Λ hΛ => (H' Λ hΛ).1⟩).2,
    ge_of_tendsto (h _ h₁ _ h₁') (.of_forall fun n => ?_),
    ge_of_tendsto (h _ h₂ _ h₂') (.of_forall fun n => ?_)⟩
  · exact avg_lower hw hb n h₁.measurable h₁' fun z _ => (H' _ ⟨z,center_mem _ _⟩).2.1
  · exact avg_lower hw hb n h₂.measurable h₂' fun z _ => (H' _ ⟨z,center_mem _ _⟩).2.2

omit [IsProbabilityMeasure μ] in
lemma lim_position (hw : admissibleCore w₀ w) (hb : 0 < β)
    (H : FiniteBounds w β C c ε K) (hl : l ≤ atTop) (h : WeakLimit (avg w β) μ l) :
    PositionBound (expect μ) C c β K (fun _ _ => True) := by
  intro v hv hn x y hr
  have hp (n z) := (H (box z (2*n)) ⟨z,center_mem _ _⟩).2.2 v hv hn x y hr
  have hg : Continuous (position v x y) := by unfold position dot u cart; fun_prop
  have hR : ∀ s, |position v x y s| ≤ 1 := fun _ => abs_cos_le_one _
  have ht := h _ hg _ hR
  refine ⟨ge_of_tendsto ht (.of_forall fun n =>
    avg_lower hw hb n hg.measurable hR fun z _ => (hp n z).1),?_⟩
  intro δ hδ _
  apply le_of_tendsto ht
  filter_upwards [(bulk_clear x (δ * radius x y)).filter_mono hl] with n hbulk
  exact avg_upper hw hb n hg.measurable hR fun z hz => (hp n z).2 δ hδ (Or.inl (hbulk z hz))

structure LimitState (μ : Measure State) (w : Core) (β C c ε : ℝ) (K : Prefactor) : Prop where
  spec : DLR μ w β
  invariant : ∀ z, μ.map (shift z) = μ
  moment : ∀ e, Integrable (fun s => sq (B s e)) μ
  edge : EdgeBound (expect μ) C β
  orient : OrientationBound (expect μ) (12*C) β
  charge : ChargeBound (expect μ) ε
  position : PositionBound (expect μ) C c β K (fun _ _ => True)
  face_int : ∀ D h, Integrable (fun s => faceTest D h s ^ 2) μ

theorem state_exists (hw : admissibleCore w₀ w) (hb : 0 < β) (hc : 0 < C)
    (H : FiniteBounds w β C c ε K) : ∃ μ, LimitState μ w β C c ε K := by
  obtain ⟨μ,hμ,l,hl,hl',h⟩ := weak_exists hw hb hc H
  obtain ⟨hD,hs⟩ := gibbs_limit hw hb hl' h
  refine ⟨μ,hD,hs,?_,fun A G => (lim_sq hw hb h (est_edge H A G)).2,
    lim_orientation hw hb hc H h,fun A G => (lim_sq hw hb h (est_face H A G)).2,
    lim_position hw hb H hl' h,fun A G => (lim_sq hw hb h (est_face H A G)).1⟩
  exact fun e => (single_B (e := e) (L := C/β) fun v =>
    lim_sq hw hb h (est_edge H {e} (fun _ => v))).1

lemma dualSq_nonneg (A : Finset Face) (g : Face → V) : 0 ≤ dualSq A g :=
  finsum_nonneg fun _ => sq_nonneg' _

omit [IsProbabilityMeasure μ] in
theorem assemble {A : ℝ} (hA : 12 ≤ A) (hw : admissibleCore w₀ w)
    (hb : 0 < β) (hc : 0 < C) (he : 0 ≤ ε) (ht : A*C < β)
    (H : LimitState μ w β C c ε K) (hs : InfiniteSpectrum μ (A*C) (A*ε)) :
    InfiniteState w β (A*C) c (A*ε) K := by
  have h₁ : 12*C/β ≤ A*C/β := by gcongr
  have h₂ : C ≤ A*C := le_mul_of_one_le_left hc.le (by linarith)
  have hp : 0 < expect μ (orient₁ 0) := lt_of_lt_of_le
    (sub_pos.mpr (h₁.trans_lt ((div_lt_one hb).mpr ht))) (H.orient 0 0).2.1
  refine ⟨μ,H.spec,H.invariant,H.moment,
    ⟨?_,?_,?_,hs,?_,hp⟩,dlr_rotate hw hb H.spec,π/6,breaks_rotation hp⟩
  · intro D G
    exact (H.edge D G).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h₂ hb.le) (Finset.sum_nonneg fun _ _ => sq_nonneg' _))
  · intro x y
    obtain ⟨h₃,h₄,h₅⟩ := H.orient x y
    exact ⟨h₃.trans h₁,(sub_le_sub_left h₁ 1).trans h₄,(sub_le_sub_left h₁ 1).trans h₅⟩
  · intro D G
    exact (H.charge D G).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left he (by linarith)) (dualSq_nonneg _ _))
  · intro v hv hn x y hr
    obtain ⟨hl,hu⟩ := H.position v hv hn x y hr
    refine ⟨le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_) hl,hu⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (neg_le_neg h₂) (sq_nonneg' _)) hb.le

end Orientation.Infinite

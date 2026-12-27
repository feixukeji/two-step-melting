import Orientation.Infinite.Average

/-! Transfer finite second moments by bounded continuous truncations and monotone convergence. -/
noncomputable section
open MeasureTheory Filter Topology Real
open scoped ENNReal
namespace Orientation.Infinite

variable {μ : Measure State} [IsProbabilityMeasure μ] {g : State → ℝ} {L : ℝ}

def truncSq (g : State → ℝ) (m : ℕ) (s : State) := min (g s ^ 2) (m : ℝ)
lemma trunc_cont (hg : Continuous g) (m : ℕ) : Continuous (truncSq g m) :=
  (hg.pow 2).min continuous_const
lemma trunc_nn (g : State → ℝ) (m : ℕ) (s : State) : 0 ≤ truncSq g m s :=
  le_min (sq_nonneg _) (Nat.cast_nonneg _)
lemma trunc_le (g : State → ℝ) (m : ℕ) (s : State) : |truncSq g m s| ≤ m :=
  (abs_of_nonneg (trunc_nn _ _ _)).le.trans (min_le_right _ _)

lemma of_trunc (hg : Continuous g)
    (H : ∀ m, (∫ s, truncSq g m s ∂μ) ≤ L) :
    Integrable (fun s => g s ^ 2) μ ∧ (∫ s, g s ^ 2 ∂μ) ≤ L := by
  have hL := (integral_nonneg (μ := μ) (trunc_nn g 0)).trans (H 0)
  let F := fun n s => ENNReal.ofReal (truncSq g n s)
  have he : (fun s => ENNReal.ofReal (g s ^ 2)) = fun s => ⨆ n, F n s := by
    funext s
    apply le_antisymm
    · obtain ⟨m,hm⟩ := exists_nat_gt (g s ^ 2)
      exact le_iSup_of_le m (by simp only [F,truncSq,min_eq_left hm.le,le_refl])
    exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hm : Monotone F := fun i j hij s => ENNReal.ofReal_le_ofReal
    (min_le_min le_rfl (Nat.cast_le.mpr hij))
  have hb : (∫⁻ s, ENNReal.ofReal (g s ^ 2) ∂μ) ≤ ENNReal.ofReal L := by
    rw [he,lintegral_iSup (fun n => (trunc_cont hg n).measurable.ennreal_ofReal) hm]
    apply iSup_le
    intro n
    have hi : Integrable (truncSq g n) μ :=
      .of_bound (trunc_cont hg n).measurable.aestronglyMeasurable _ (.of_forall (trunc_le g n))
    exact (ofReal_integral_eq_lintegral_ofReal hi (.of_forall (trunc_nn _ _))).ge.trans
      (ENNReal.ofReal_le_ofReal (H n))
  have hn : 0 ≤ᵐ[μ] fun s => g s ^ 2 := .of_forall fun _ => sq_nonneg _
  have hs := (hg.pow 2).measurable.aestronglyMeasurable (μ := μ)
  refine ⟨⟨hs,(hasFiniteIntegral_iff_ofReal hn).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hs]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans (ENNReal.toReal_ofReal hL).le

variable {w : Core} {w₀ β C c ε : ℝ} {K : Prefactor}

def SqEstimate (w : Core) (β : ℝ) (g : State → ℝ) (L : ℝ) :=
  Continuous g ∧ (∀ Λ, Controlled Λ g) ∧ ∀ Λ : Region, Λ.Nonempty →
    gibbs Λ w β (fun s => g s ^ 2) ≤ L

lemma trunc_avg (hw : admissibleCore w₀ w) (hb : 0 < β)
    (H : SqEstimate w β g L) (n m : ℕ) : (∫ s, truncSq g m s ∂avg w β n) ≤ L := by
  apply avg_upper hw hb n (trunc_cont H.1 m).measurable (trunc_le g m)
  intro z _
  let Λ := box z (2*n)
  apply le_trans _ (H.2.2 Λ ⟨z,center_mem _ _⟩)
  apply div_le_div_of_nonneg_right _ (mass_pos Λ 0 0 0 hw hb (vacuum_allowed hw)).le
  apply integral_mono (int_num Λ hw hb (trunc_cont H.1 m).measurable (trunc_le g m) 0)
    ((H.2.1 Λ).moment hw hb 0 0 2)
  intro p
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (density_nonneg _ _ _ _ _ _ _)

lemma lim_sq (hw : admissibleCore w₀ w) (hb : 0 < β)
    {l : Filter ℕ} [l.NeBot] (h : WeakLimit (avg w β) μ l)
    (H : SqEstimate w β g L) :
    Integrable (fun s => g s ^ 2) μ ∧ (∫ s, g s ^ 2 ∂μ) ≤ L := by
  apply of_trunc H.1
  exact fun m => le_of_tendsto (h _ (trunc_cont H.1 m) _ (trunc_le g m))
    (.of_forall fun n => trunc_avg hw hb H n m)

lemma est_edge (H : FiniteBounds w β C c ε K) (A : Finset Edge) (G : Edge → V) :
    SqEstimate w β (edgeTest A G) (C/β * ∑ e ∈ A, sq (G e)) := by
  refine ⟨?_,fun _ => Controlled.edge A G,fun Λ hΛ => (H Λ hΛ).1 _ _⟩
  have := cont_B
  unfold edgeTest dot
  fun_prop

lemma est_face (H : FiniteBounds w β C c ε K) (A : Finset Face) (h : Face → V) :
    SqEstimate w β (faceTest A h) (ε * dualSq A h) := by
  refine ⟨?_,fun _ => Controlled.face A h,fun Λ hΛ => (H Λ hΛ).2.1 _ _⟩
  exact continuous_finsetSum _ fun f _ =>
    (continuous_of_discreteTopology (f := fun x => dot (h f) (lat x))).comp (cont_q f)

lemma single_B {ν : Measure State} {e : Edge}
    (h : ∀ v, Integrable (fun s => edgeTest {e} (fun _ => v) s ^ 2) ν ∧
      (∫ s, edgeTest {e} (fun _ => v) s ^ 2 ∂ν) ≤ L * ∑ _i ∈ ({e} : Finset Edge), sq v) :
    Integrable (fun s => sq (B s e)) ν ∧ (∫ s, sq (B s e) ∂ν) ≤ 2*L := by
  have hx := h (1,0)
  have hy := h (0,1)
  simp [edgeTest,sq,dot] at hx hy
  simp only [sq,dot,← pow_two]
  refine ⟨hx.1.add hy.1,?_⟩
  rw [integral_add hx.1 hy.1]
  linarith [hx.2,hy.2]

lemma avg_B (hw : admissibleCore w₀ w) (hb : 0 < β)
    (H : FiniteBounds w β C c ε K) (e : Edge) (n : ℕ) :
    Integrable (fun s => sq (B s e)) (avg w β n) ∧
      (∫ s, sq (B s e) ∂avg w β n) ≤ 2*(C/β) := by
  have := avg_prob hw hb n
  apply single_B
  intro v
  have h := est_edge H {e} (fun _ => v)
  exact of_trunc h.1 (trunc_avg hw hb h n)

end Orientation.Infinite

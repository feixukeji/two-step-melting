import Orientation.Joint.Finite

/-! A single characteristic function estimate suffices for all three test classes.
The comparison uses the actual extension PB, including the phonons. -/
noncomputable section
open Real
namespace Orientation

def phaseBudget (Λ : Region) (h : Face → V) (H : ℝ) : Prop :=
  (∃ R : Edge → V, (∀ e, reciprocal (R e)) ∧
    ∀ S : Finset Edge, ∑ e ∈ S, sq (dual h e - R e) ≤ H) ∨
  (∃ L : ℝ, 0 ≤ L ∧ (∀ f ∈ faces Λ, ∀ g ∈ faces Λ,
    sq (h f - h g) ≤ L * sq (center f - center g)) ∧ (faces Λ).card * L ≤ H)

def extensionCost (Λ : Region) (s : Edge → ℝ) := ∑ e ∈ edges Λ, s e ^ 2

lemma extensionCost_nonneg (Λ : Region) (s : Edge → ℝ) : 0 ≤ extensionCost Λ s :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma jointObs_scale (Λ : Region) (s : Edge → ℝ) (h : Face → V) (t : ℝ) (z : State) :
    jointObs Λ (t • s) (t • h) z = t * jointObs Λ s h z := by
  simp only [jointObs,edgeTest,faceTest,mul_sub,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> simp [dot] <;> ring

lemma extensionCost_scale (Λ : Region) (s : Edge → ℝ) (t : ℝ) :
    extensionCost Λ (t • s) = t^2 * extensionCost Λ s := by
  simp [extensionCost,mul_pow,Finset.mul_sum]

lemma ordinary_budget {Λ : Region} {K β ε M : ℝ} (hk : 0 < K) (hb : 0 < β)
    (he : 0 < ε) {s : Edge → ℝ} {h : Face → V}
    (hm : ∀ S : Finset Edge, K / β * (∑ e ∈ S, s e ^ 2) +
      ε / 2 * (∑ e ∈ S, sq (dual h e)) ≤ M) (t : ℝ) :
    phaseBudget Λ (t • h) (t^2 * ((M - K/β * extensionCost Λ s) / (ε/2))) := by
  refine Or.inl ⟨0, fun e => ⟨⟨0,by simp [dot]⟩,⟨0,by simp [dot]⟩⟩,fun S => ?_⟩
  have hd (e : Edge) : sq (dual (t • h) e - (0 : Edge → V) e) = t^2 * sq (dual h e) := by
    have h' : dual (t • h) e = t • dual h e := by
      unfold dual
      split_ifs <;> simp [smul_sub]
    rw [h']
    simp [sq,dot]
    ring
  simp_rw [hd,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  have h₁ : extensionCost Λ s ≤ ∑ e ∈ edges Λ ∪ S, s e ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => sq_nonneg _)
  have h₂ : ∑ e ∈ S, sq (dual h e) ≤ ∑ e ∈ edges Λ ∪ S, sq (dual h e) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun _ _ _ => sq_nonneg' _)
  linarith only [hm (edges Λ ∪ S),mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ K/β),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ ε/2)]

variable {Λ : Region} {E : Expectation} {K β ε : ℝ}

lemma joint_of_comparison (hk : 0 < K) (hb : 0 < β) (he : 0 < ε)
    (hc : ∀ s h H, phaseBudget Λ h H →
      exp (-(K/β * extensionCost Λ s + ε/2 * H)) ≤ E (fun z => cos (jointObs Λ s h z))) :
    JointBound Λ E K β ε := by
  intro s h M hm t
  have h' := hc (t • s) _ _ (ordinary_budget hk hb he hm t)
  simp_rw [jointObs_scale,extensionCost_scale] at h'
  apply le_trans (le_of_eq ?_) h'
  congr 1
  field_simp
  ring

lemma lip_of_comparison {w₀ : ℝ} {w : Core} (hw : admissibleCore w₀ w) (hb : 0 < β)
    (hc : ∀ s h H, phaseBudget Λ h H →
      exp (-(K/β * extensionCost Λ s + ε/2 * H)) ≤
        gibbs Λ w β (fun z => cos (jointObs Λ s h z))) :
    LipVariance Λ (gibbs Λ w β) ε := by
  intro h L hL hg
  let M := ε * (faces Λ).card * L / 2
  have hv (t : ℝ) : exp (-M*t^2) ≤
      gibbs Λ w β (fun z => cos (t * faceTest (faces Λ) h z)) := by
    have ht : phaseBudget Λ (t • h) ((faces Λ).card * (t^2 * L)) := by
      refine Or.inr ⟨_,by positivity,fun f hf g hg' => ?_,le_rfl⟩
      have hd : sq ((t • h) f - (t • h) g) = t^2 * sq (h f - h g) := by
        simp [sq,dot]
        ring
      rw [hd,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hg f hf g hg') (sq_nonneg _)
    have h' := hc (t • (0 : Edge → ℝ)) _ _ ht
    simp_rw [jointObs_scale,extensionCost_scale] at h'
    have heq (z : State) : jointObs Λ 0 h z = -faceTest (faces Λ) h z := by
      simp [jointObs,edgeTest,dot]
    simp only [heq,mul_neg,cos_neg,show extensionCost Λ 0 = 0 by simp [extensionCost],
      mul_zero,zero_add] at h'
    apply le_trans (le_of_eq ?_) h'
    unfold M
    congr 1
    ring
  exact (variance_of_cosine hw hb (Controlled.face _ _) M hv).trans_eq (by unfold M; ring)

lemma wrapped_of_comparison (he : ε/2 ≤ K/β)
    (hc : ∀ s h H, phaseBudget Λ h H →
      exp (-(K/β * extensionCost Λ s + ε/2 * H)) ≤ E (fun z => cos (jointObs Λ s h z))) :
    WrappedJoint Λ E K β := by
  intro s h R hR M hm
  have ht : ∀ S : Finset Edge, ∑ e ∈ S, sq (dual h e - R e) ≤ M - extensionCost Λ s := by
    intro S
    have h₁ : extensionCost Λ s ≤ ∑ e ∈ edges Λ ∪ S, s e ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => sq_nonneg _)
    have h₂ : ∑ e ∈ S, sq (dual h e - R e) ≤ ∑ e ∈ edges Λ ∪ S, sq (dual h e - R e) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun _ _ _ => sq_nonneg' _)
    linarith only [hm (edges Λ ∪ S),h₁,h₂]
  apply le_trans _ (hc s h _ (Or.inl ⟨R,hR,ht⟩))
  have hn : 0 ≤ M - extensionCost Λ s := by simpa using ht ∅
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right he hn]

theorem bounds_of_comparison {a A T K : ℝ} (ha : 0 < a) (hA : 0 < A) (ht : 0 < T) (hk : 0 < K)
    (hc : ∀ w₀ w, admissibleCore w₀ w → ∀ β : ℝ, 0 < β → T ≤ min 1 w₀ * β →
      ∀ Λ : Region, Λ.Nonempty → ∀ s h H, phaseBudget Λ h H →
        exp (-(K/β * extensionCost Λ s + A * exp (-a * min 1 w₀ * β)/2 * H)) ≤
          gibbs Λ w β (fun z => cos (jointObs Λ s h z))) :
    Concentration ∧ LipConcentration ∧ WrappedConcentration ∧ FiniteVolume := by
  have hj : Concentration := by
    refine ⟨K,A,a,T,hk,hA,ha,fun w₀ w hw β hb hT Λ hn => ?_⟩
    exact joint_of_comparison hk hb (by positivity) (hc w₀ w hw β hb hT Λ hn)
  have hl : LipConcentration := by
    refine ⟨a,A,T,ha,hA,ht,fun w₀ w hw β hT Λ hn => ?_⟩
    have hb := pos_of_mul_pos_right (ht.trans_le hT) (lt_min zero_lt_one hw.1).le
    exact lip_of_comparison hw hb (hc w₀ w hw β hb hT Λ hn)
  have hr : WrappedConcentration := by
    obtain ⟨D,hD,hth⟩ := beta_threshold a (2*K/A) T ha (by positivity)
    refine ⟨K,D,hk,hD,?_⟩
    intro w₀ w hw l β hβ Λ hn
    obtain ⟨hb,hT,he⟩ := hth l β (lt_min zero_lt_one hw.1) (min_le_left _ _) hβ
    apply wrapped_of_comparison _ (hc w₀ w hw β hb hT Λ hn)
    change A * exp (-a*l*β)/2 ≤ K/β
    rw [le_div_iff₀ hb]
    linarith only [(le_div_iff₀ hA).mp he]
  exact ⟨hj,hl,hr,finite_volume_of_bounds hj hl hr⟩

end Orientation

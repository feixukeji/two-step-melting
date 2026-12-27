import Orientation.Stress
import Orientation.Rigidity

/-! Full-plane stress and dual potential decomposition (6.3) for finite tests.
The norm bound is stated on *every* finite partial sum. -/
noncomputable section
open Function Real
namespace Orientation

def trunc (D : Finset Edge) (s : Edge → ℝ) : StressSpace :=
  ∑ e ∈ D, lp.single 2 e (s e)

def asStress (φ : StressSpace →L[ℝ] ℝ) (e : Edge) := φ (lp.single 2 e 1)

lemma eval_trunc (φ : StressSpace →L[ℝ] ℝ) (D : Finset Edge) (s : Edge → ℝ) :
    φ (trunc D s) = ∑ e ∈ D, asStress φ e * s e := by
  rw [trunc,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hh : (lp.single 2 i (s i) : StressSpace) = s i • (lp.single 2 i 1 : StressSpace) := by
    rw [← lp.single_smul]
    simp
  rw [hh,map_smul,smul_eq_mul,mul_comm]
  rfl

lemma stress_partial (φ : StressSpace →L[ℝ] ℝ) (D : Finset Edge) :
    ∑ e ∈ D, asStress φ e ^ 2 ≤ ‖φ‖^2 := by
  let y := trunc D (asStress φ)
  have hy : ‖y‖^2 = ∑ e ∈ D, asStress φ e ^ 2 := by
    simpa [y,trunc,Real.norm_eq_abs] using lp.norm_sum_single
      (E := fun _ : Edge => ℝ) (p := 2) (by norm_num) (asStress φ) D
  have hw : ‖y‖^2 = φ y := by rw [hy]; simp [y,eval_trunc,pow_two]
  have hl : ‖y‖^2 ≤ ‖φ‖ * ‖y‖ :=
    hw.le.trans ((le_abs_self _).trans (φ.le_opNorm y))
  rw [← hy]
  nlinarith [sq_nonneg (‖φ‖ - ‖y‖)]

lemma trunc_lift {X : Edge → V} (D : Finset Edge)
    (h : ∀ e, e ∉ D → X e = 0) (hc : ∀ f, curl X f = 0) :
    Lift (trunc D (P X)) X := by
  refine ⟨D.finite_toSet.subset (fun e he => by_contra fun hn => he (h e hn)),hc,?_⟩
  intro e
  simp only [trunc,lp.coeFn_sum,lp.coeFn_single, Finset.sum_apply,Finset.sum_pi_single]
  split
  · rfl
  next he => simp [P,h e he,dot]

def cut {ι : Type} (D : Finset ι) (G : ι → V) : ι → V := (D : Set ι).indicator G

lemma test_restrict {ι : Type} [DecidableEq ι] (D S : Finset ι) (G X : ι → V) (hX : ∀ e, e ∉ S → X e = 0) :
    ∑ e ∈ D, dot (G e) (X e) = ∑ e ∈ S, dot (cut D G e) (X e) := by
  have h : ∑ e ∈ D, dot (G e) (X e) = ∑ e ∈ D, dot (cut D G e) (X e) := by
    apply Finset.sum_congr rfl
    intro e he
    simp [cut,he]
  rw [h]
  apply Eq.trans (b := ∑ e ∈ D ∪ S, dot (cut D G e) (X e))
  · exact Finset.sum_subset Finset.subset_union_left fun i _ hi => by simp [cut,hi,dot]
  · exact (Finset.sum_subset Finset.subset_union_right fun i _ hi => by simp [hX i hi,dot]).symm

lemma cut_sq {ι : Type} (D S : Finset ι) (G : ι → V) :
    ∑ i ∈ S, sq (cut D G i) ≤ ∑ i ∈ D, sq (G i) := by
  classical
  calc
    _ ≤ ∑ i ∈ D ∪ S, sq (cut D G i) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ => sq_nonneg' _
    _ = ∑ i ∈ D, sq (cut D G i) :=
      (Finset.sum_subset Finset.subset_union_left fun i _ hi => by simp [cut,hi]).symm
    _ = _ := Finset.sum_congr rfl fun i hi => by simp [cut,hi]

lemma dual_balance (D : Finset Edge) (G : Edge → V) (φ : StressSpace →L[ℝ] ℝ)
    (hφ : ∀ (y : StressSpace) (X : Edge → V), Lift y X → φ y = ∑ e ∈ D, dot (G e) (X e))
    (x : T) : divAt (fun e => cut D G e - asStress φ e • dir e) x = 0 := by
  let H := fun e => cut D G e - asStress φ e • dir e
  suffices ∀ v : V, dot (divAt H x) v = 0 from sq_eq_zero.mp (this _)
  intro v
  have hp := hφ _ _ (trunc_lift (starEdges x) (bump_support x v) (curl_d _))
  rw [eval_trunc,test_restrict D (starEdges x) _ _ (bump_support x v)] at hp
  rw [← divergence]
  have he (e : Edge) : dot (H e) (d (bump x v) e) =
      dot (cut D G e) (d (bump x v) e) - asStress φ e * P (d (bump x v)) e := by
    simp [H,P,dot]
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,hp,sub_self]

lemma remainder_sq (v : V) (e : Edge) (r : ℝ) :
    sq (v - r • dir e) ≤ 2 * sq v + 2 * r^2 := by
  have hu : sq (r • dir e) = r^2 := by
    calc
      _ = r^2 * sq (J (dir e)) := by simp [sq,J,dot]; ring
      _ = _ := by rw [dir_unit,mul_one]
  have hz := sq_nonneg' (v + r • dir e)
  simp only [sq,dot,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at hu hz ⊢
  linarith

theorem split_test (D : Finset Edge) (G : Edge → V) :
    ∃ (s : Edge → ℝ) (h : Face → V),
      (∀ e, cut D G e = s e • dir e + dual h e) ∧
      ∀ S : Finset Edge, (∑ e ∈ S, s e ^ 2) + (∑ e ∈ S, sq (dual h e)) ≤
        14 * ∑ e ∈ D, sq (G e) := by
  obtain ⟨φ,hN,hφ⟩ := stress_extension D G
  obtain ⟨h,hh⟩ := dual_potential _ (dual_balance D G φ hφ)
  refine ⟨asStress φ,h,fun e => ?_,fun S => ?_⟩
  · rw [hh]
    dsimp
    abel
  · have hg : 0 ≤ ∑ e ∈ D, sq (G e) := Finset.sum_nonneg fun _ _ => sq_nonneg' _
    have hs := (stress_partial φ S).trans (pow_le_pow_left₀ (norm_nonneg _) hN 2)
    rw [mul_pow,Real.sq_sqrt hg] at hs
    have ht := Finset.sum_le_sum (s := S) fun e _ => remainder_sq (cut D G e) e (asStress φ e)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at ht
    rw [hh]
    linarith [cut_sq D S G]

end Orientation

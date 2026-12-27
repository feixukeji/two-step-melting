import Melting.Upper.Lifts

/-! Full expansion of the re-centered integral in the displacement cell
and integer lift variables. Both finite sums are exact. -/
noncomputable section
open Orientation MeasureTheory Real Finset
namespace Melting.Upper

variable {Λ : Region} {κ K t C : ℝ} {n : ℕ} (hk : 1 ≤ κ) (hu : κ ≤ K)

def residualWeight (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (t : ℝ) (X : Edge → V)
    (z : Disp Λ) (i : Slip Λ) :=
  allKernels t (noise z (liftArray X)) (edges Λ) i *
    ∏ f ∈ faces Λ, (1 + globalError hk hu n (curl (extend (edges Λ) i) f)
        (faceArg Λ (liftArray X) f))

lemma label_sum (ht : 0 < t) (n : ℕ) (X : Edge → V) (z : Disp Λ)
    {L : Finset Face} (hl : L ⊆ faces Λ) :
    (∑ S ∈ (edges Λ).powerset, labelValue hk hu n t (liftArray X) (L.disjSum S) z) =
      integrateLifts hk hu n t (liftArray X) z L (edges Λ) := by
  classical
  have h1 : (edges Λ).powerset.filter (fun S => Disjoint (cover Λ L) S) =
      ((edges Λ) \ (cover Λ L)).powerset := by
    ext S
    simp [subset_sdiff,disjoint_comm]
  have he := lifts_outside hk hu n X z ht hl ((edges Λ) \ (cover Λ L))
    sdiff_subset disjoint_sdiff
  rw [union_sdiff_of_subset (cover_subset Λ L),prod_one_add,mul_sum] at he
  rw [he,← h1,sum_filter]
  apply sum_congr rfl
  intro S _
  simp only [labelValue,validLabels,toLeft_disjSum,toRight_disjSum]

lemma sum_alphabet {M : Type} [AddCommMonoid M] (Λ : Region) (f : Finset Label → M) :
    (∑ B ∈ (alphabet Λ).powerset, f B) =
      ∑ L ∈ (faces Λ).powerset, ∑ S ∈ (edges Λ).powerset, f (L.disjSum S) := by
  rw [← sum_product (faces Λ).powerset (edges Λ).powerset (fun p => f (p.1.disjSum p.2))]
  exact sum_bij' (fun B _ => (B.toLeft,B.toRight)) (fun p _ => p.1.disjSum p.2)
    (fun B hb => by simpa [alphabet,subset_disjSum] using hb)
    (fun p hp => by simpa [alphabet,subset_disjSum] using hp)
    (fun B _ => toLeft_disjSum_toRight) (fun p _ => by simp) (fun B _ => congrArg f toLeft_disjSum_toRight.symm)

lemma residual_eq (n : ℕ) (t : ℝ) (X : Edge → V) (z : Disp Λ) (i : Slip Λ) :
    residualWeight hk hu n t X z i =
      ∑ L ∈ (faces Λ).powerset,
        liftProduct hk hu n t (liftArray X) z L (edges Λ) (extend (edges Λ) i) := by
  rw [residualWeight,prod_one_add,mul_sum]
  rfl

lemma residual_integrable (ht : 0 < t) (n : ℕ) (X : Edge → V) (z : Disp Λ) :
    Integrable (residualWeight hk hu n t X z) Measure.count := by
  rw [show residualWeight hk hu n t X z = fun i =>
      ∑ L ∈ (faces Λ).powerset, liftProduct hk hu n t (liftArray X) z L (edges Λ)
        (extend (edges Λ) i) from funext (residual_eq hk hu n t X z)]
  exact integrable_finsetSum _ (fun L _ => lift_integrable hk hu n X z ht L _)

theorem object_sum (ht : 0 < t) (n : ℕ) (X : Edge → V) (z : Disp Λ) :
    (∫ i, residualWeight hk hu n t X z i ∂Measure.count) =
      ∑ B ∈ (alphabet Λ).powerset, labelValue hk hu n t (liftArray X) B z := by
  simp_rw [residual_eq]
  rw [sum_alphabet,integral_finsetSum _ (fun L _ => lift_integrable hk hu n X z ht L _)]
  exact sum_congr rfl fun _ hl => (label_sum hk hu ht n X z (mem_powerset.mp hl)).symm

lemma label_integrable (H : Parameters K t C n) (X : Edge → V) {B : Finset Label}
    (hb : B ⊆ alphabet Λ) : IntegrableOn (labelValue hk hu n t (liftArray X) B) (cell Λ) := by
  classical
  by_cases hv : validLabels Λ B
  · let P := triangular (subset_disjSum.mp hb).1 B.toRight
    let Y := fun e : ↥(cover Λ B.toLeft) => liftR (X e)
    let Z := fun e : ↥B.toRight => liftR (X e)
    have he : labelValue hk hu n t (liftArray X) B = P.value hk hu n t Y Z :=
      funext fun z => label_eq hk hu _ _ _ z hb hv
    rw [he]
    apply Integrable.of_bound (P.measurable_value hk hu Y Z _ _).aestronglyMeasurable
      ((activity^3)^Fintype.card ↥B.toLeft * activity^Fintype.card ↥B.toRight)
    exact Filter.Eventually.of_forall (P.bound hk hu H
      (by simp [Y,imaginary,liftR]) (by simp [Z,imaginary,liftR]))
  · have he : (labelValue hk hu n t (liftArray X) B : Disp Λ → ℂ) = 0 := by
      funext z
      simp [labelValue,hv]
    rw [he]
    exact integrable_zero _ _ _

def residualIntegral (Λ : Region) (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (t : ℝ)
    (X : Edge → V) (χ : Disp Λ → ℂ) :=
  ∫ z in cell Λ, χ z * ∫ i, residualWeight hk hu n t X z i ∂Measure.count

theorem residual_partition (H : Parameters K t C n) (X : Edge → V) (Λ : Region) :
    residualIntegral Λ hk hu n t X (fun _ => 1) =
      ((polymers Λ).Z (fun i => labelWeight Λ hk hu n t X i.val) univ : ℂ) := by
  unfold residualIntegral
  simp_rw [one_mul,object_sum hk hu H.ht]
  rw [integral_finsetSum _ (fun B hb => label_integrable hk hu H X (mem_powerset.mp hb)),
    ← expand_partition,Complex.ofReal_sum]
  exact sum_congr rfl fun B _ => (label_real hk hu _ _ _ B).symm

theorem residual_source (H : Parameters K t C n) (X : Edge → V) (x : ↥Λ) {v : V} (hv : Wave v) :
    residualIntegral Λ hk hu n t X (positionFactor v x) =
      ∑ i ∈ (polymers Λ).atSite univ x.val,
        labelInsertion hk hu n t (liftArray X) x v i.val *
        ((polymers Λ).Z (fun j => labelWeight Λ hk hu n t X j.val)
          ((polymers Λ).away univ i):ℂ) := by
  have hm : Measurable (positionFactor v x) := by
    unfold positionFactor phase cart dot
    fun_prop
  have hi (B) (hb : B ∈ (alphabet Λ).powerset) :
      IntegrableOn (fun z => positionFactor v x z * labelValue hk hu n t (liftArray X) B z)
        (cell Λ) := by
    have h := label_integrable hk hu H X (mem_powerset.mp hb)
    refine h.norm.mono' (hm.aestronglyMeasurable.mul h.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul,positionFactor,phase_norm,one_mul]
  unfold residualIntegral
  simp_rw [object_sum hk hu H.ht,mul_sum]
  rw [integral_finsetSum _ hi,← expand_source hk hu _ _ _ x hv]
  rfl

end Melting.Upper

import Melting.Upper.SplitWeight

/-! Compatible-polymer sum and single-source numerator for real X. -/
noncomputable section
open Orientation MeasureTheory Finset
open scoped ComplexConjugate Classical
namespace Melting.Upper

variable {Λ : Region} {κ K C t : ℝ} {n : ℕ} (hk : 1 ≤ κ) (hu : κ ≤ K)

lemma real_face (n : ℕ) (b : T) (x : V) :
    conj (globalError hk hu n b (liftR x)) = globalError hk hu n b (liftR x) := by
  have ha : average n (liftR x) = liftR ((n:ℝ)⁻¹ • x) := by
    ext <;> simp [average,liftR,Complex.real_smul]
  simp only [globalError,ha,globalChart_real]
  simp [pair,liftR,← Complex.exp_conj]

lemma real_curl (Λ : Region) (X : Edge → V) (f : Face) :
    faceArg Λ (liftArray X) f = liftR (curl (truncate (edges Λ) X) f) := by
  have he (e) : truncate (edges Λ) (liftArray X) e = liftR (truncate (edges Λ) X e) := by
    by_cases h : e ∈ edges Λ <;> simp [truncate,liftArray,h]
  simp only [faceArg,curl,he]
  split <;> simp

lemma real_kernel (t : ℝ) (x : V) (i : T) :
    conj (kernel t (liftR x) i) = kernel t (liftR x) i := by
  simp only [kernel,liftHeat,← liftR_add,bell_real,map_div₀,Complex.conj_ofReal]

lemma label_real (n : ℕ) (t : ℝ) (X : Edge → V) (B : Finset Label) :
    ((labelIntegral Λ hk hu n t (liftArray X) B).re:ℂ) =
      labelIntegral Λ hk hu n t (liftArray X) B := by
  classical
  apply Complex.conj_eq_iff_re.mp
  rw [labelIntegral,← integral_conj]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  dsimp only
  have hn (e) : noise z (liftArray X) e = liftR (link z e - X e) := by simp [noise,liftArray]
  unfold labelValue
  split
  · rw [map_mul,map_prod,integrateLifts,← integral_conj]
    congr 1
    · apply integral_congr_ae
      refine Filter.Eventually.of_forall fun i => ?_
      simp only [liftProduct,map_mul,map_prod,hn,real_kernel,real_curl,real_face]
    · apply prod_congr rfl
      intro e _
      rw [hn,deltaEdge,map_sub,map_one,map_div₀,Complex.conj_ofReal]
      have hθ (y : V) : conj (thetaSum t (liftR y)) = thetaSum t (liftR y) := by
        have he : thetaSum t (liftR y) =
            Complex.ofReal (∑' i, Real.exp (-metricSq (vec i+y)/(2*t))) := by
          simp only [thetaSum,liftHeat,← liftR_add,bell_real,Complex.ofReal_tsum]
        rw [he,Complex.conj_ofReal]
      rw [hθ]
  · exact map_zero _

lemma label_bounds (H : Parameters K t C n) {B : Finset Label} (hb : B ⊆ alphabet Λ)
    (X : Edge → V) (x : ↥Λ) (v : V) :
    |(labelIntegral Λ hk hu n t (liftArray X) B).re| ≤ major B ∧
    ‖labelInsertion hk hu n t (liftArray X) x v B‖ ≤ major B := by
  classical
  have hp := activity_pos
  by_cases hv : validLabels Λ B
  · let P := triangular (subset_disjSum.mp hb).1 B.toRight
    let Y := fun e : ↥(cover Λ B.toLeft) => liftR (X e)
    let Z := fun e : ↥B.toRight => liftR (X e)
    have hy : ∀ e, ‖imaginary (Y e)‖ ≤ 1 := by simp [Y,imaginary,liftR]
    have hz : ∀ e, ‖imaginary (Z e)‖ ≤ 1 := by simp [Z,imaginary,liftR]
    have h := P.uninserted_bound hk hu H hy hz
    have h' := P.insertion_bound hk hu H hy hz x v
    simp only [Fintype.card_coe] at h h'
    unfold labelIntegral labelInsertion
    simp_rw [label_eq hk hu n t _ _ hb hv]
    exact ⟨(Complex.abs_re_le_norm _).trans h,h'⟩
  · have hm : 0 ≤ major B := by unfold major; positivity
    simp [labelIntegral,labelInsertion,withSource,labelValue,hv,hm]

lemma label_off (X : Edge → CV) (n : ℕ) (t : ℝ) (x : ↥Λ) {v : V} (hv : Wave v)
    (B : Finset Label) (hb : B ⊆ alphabet Λ) (hx : x.val ∉ B.biUnion (vertices Λ)) :
    labelInsertion hk hu n t X x v B = 0 := by
  have hp : readsSite {x.val} (positionFactor v x) := by
    intro y z h
    rw [positionFactor,positionFactor,h x (mem_singleton_self _)]
  have h0 := interior_zero hv x (f := fun _ => 1) (fun _ _ => rfl)
    (S := ∅) (fun _ _ _ => rfl) (by simp)
  simp only [withSource,mul_one] at h0
  rw [labelInsertion,withSource,site_split (disjoint_singleton_left.mpr hx)
    hp (label_reads hk hu n t X hb),h0,zero_mul]

def labelWeight (Λ : Region) (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (t : ℝ)
    (X : Edge → V) (B : Finset Label) := (labelIntegral Λ hk hu n t (liftArray X) B).re

lemma weight_union (X : Edge → V) (n : ℕ) (t : ℝ) (B : Finset Label) (hb : B ⊆ alphabet Λ)
    (D : Finset Label) (hd : D ⊆ alphabet Λ)
    (hs : Disjoint (B.biUnion (vertices Λ)) (D.biUnion (vertices Λ))) :
    labelWeight Λ hk hu n t X (B ∪ D) =
      labelWeight Λ hk hu n t X B * labelWeight Λ hk hu n t X D := by
  apply Complex.ofReal_injective
  rw [labelWeight,labelWeight,labelWeight,Complex.ofReal_mul,label_real,label_real,label_real]
  exact labelIntegral_union hk hu _ _ _ hb hd hs

theorem expand_partition (Λ : Region) (n : ℕ) (t : ℝ) (X : Edge → V) :
    (∑ B ∈ (alphabet Λ).powerset, labelWeight Λ hk hu n t X B) =
      (polymers Λ).Z (fun i => labelWeight Λ hk hu n t X i.val) univ :=
  (splitParts Λ).denominator _ (by simp [labelWeight,labelIntegral_empty])
    (weight_union hk hu X n t)

theorem expand_source (n : ℕ) (t : ℝ) (X : Edge → V) (x : ↥Λ) {v : V} (hv : Wave v) :
    (∑ B ∈ (alphabet Λ).powerset, labelInsertion hk hu n t (liftArray X) x v B) =
      ∑ i ∈ (polymers Λ).atSite univ x.val,
        labelInsertion hk hu n t (liftArray X) x v i.val *
        ((polymers Λ).Z (fun j => labelWeight Λ hk hu n t X j.val)
          ((polymers Λ).away univ i):ℂ) := by
  refine (splitParts Λ).numerator x.val (labelWeight Λ hk hu n t X) _
    (by simp [labelWeight,labelIntegral_empty]) (weight_union hk hu X n t)
    (label_off hk hu _ n t x hv) ?_
  intro B hb D hd hs hx
  rw [labelWeight,label_real]
  exact labelInsertion_union hk hu _ _ _ _ _ hb hd hs hx

end Melting.Upper

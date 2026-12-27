import Melting.Upper.LabelWeight

/-! Disjoint labels factor, both before and after the site integral. -/
noncomputable section
open Orientation MeasureTheory Finset
namespace Melting.Upper

variable {Λ : Region} {κ K : ℝ} (hk : 1 ≤ κ) (hu : κ ≤ K)
  (n : ℕ) (t : ℝ) (X : Edge → CV) (z : Disp Λ)

lemma product_agree {L : Finset Face} {S : Finset Edge}
    (hl : L ⊆ faces Λ) (hs : cover Λ L ⊆ S) (he : S ⊆ edges Λ) (i : ↥S → T) :
    liftProduct hk hu n t X z L (cover Λ L) (extend S i) =
      liftProduct hk hu n t X z L (cover Λ L) (extend _ (cut hs i)) := by
  unfold liftProduct
  congr 1
  · apply prod_congr rfl
    intro e hh
    simp [extend,cut,hh,hs hh]
  · apply prod_congr rfl
    intro f hf
    rw [curl_agree hl hs he i f hf]

lemma integrate_union {L M : Finset Face} (hl : L ⊆ faces Λ) (hm : M ⊆ faces Λ)
    (hd : Disjoint L M) (hc : Disjoint (cover Λ L) (cover Λ M)) :
    integrateLifts hk hu n t X z (L ∪ M) (cover Λ (L ∪ M)) =
      integrateLifts hk hu n t X z L (cover Λ L) * integrateLifts hk hu n t X z M (cover Λ M) := by
  have he := union_subset (cover_subset Λ L) (cover_subset Λ M)
  rw [cover_union]
  unfold integrateLifts
  rw [← lift_split hc
    (fun i => liftProduct hk hu n t X z L (cover Λ L) (extend _ i))
    (fun i => liftProduct hk hu n t X z M (cover Λ M) (extend _ i))]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun i => ?_
  dsimp only
  rw [← product_agree hk hu n t X z hl subset_union_left he,
    ← product_agree hk hu n t X z hm subset_union_right he]
  unfold liftProduct
  rw [prod_union hc,prod_union hd]
  ring

variable {B C : Finset Label}

lemma separated (hs : Disjoint (B.biUnion (vertices Λ)) (C.biUnion (vertices Λ))) :
    Disjoint (bonds Λ B) (bonds Λ C) := by
  rw [vertices_eq,vertices_eq] at hs
  apply disjoint_left.mpr
  intro e hb hc
  exact disjoint_left.mp hs (mem_biUnion.mpr ⟨e,hb,mem_insert_self _ _⟩)
    (mem_biUnion.mpr ⟨e,hc,mem_insert_self _ _⟩)

lemma labels_disjoint (hb : B ⊆ alphabet Λ)
    (hs : Disjoint (B.biUnion (vertices Λ)) (C.biUnion (vertices Λ))) : Disjoint B C := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨x,hx⟩ := vertices_nonempty Λ i (hb hi)
  exact disjoint_left.mp hs (mem_biUnion.mpr ⟨i,hi,hx⟩) (mem_biUnion.mpr ⟨i,hj,hx⟩)

lemma label_union (hb : B ⊆ alphabet Λ) (hc : C ⊆ alphabet Λ)
    (hs : Disjoint (B.biUnion (vertices Λ)) (C.biUnion (vertices Λ))) :
    labelValue hk hu n t X (B ∪ C) z =
      labelValue hk hu n t X B z * labelValue hk hu n t X C z := by
  classical
  have hd := separated hs
  rw [bonds_eq,bonds_eq,disjoint_union_left,disjoint_union_right,disjoint_union_right] at hd
  have hL : Disjoint B.toLeft C.toLeft :=
    disjoint_left.mpr fun _ i j => disjoint_left.mp (labels_disjoint hb hs)
      (mem_toLeft.mp i) (mem_toLeft.mp j)
  have hl : (B ∪ C).toLeft = B.toLeft ∪ C.toLeft := by ext; simp
  have hr : (B ∪ C).toRight = B.toRight ∪ C.toRight := by ext; simp
  have ht : validLabels Λ (B ∪ C) ↔ validLabels Λ B ∧ validLabels Λ C := by
    simp only [validLabels,hl,hr,cover_union,disjoint_union_left,disjoint_union_right,
      hd.1.2,hd.2.1.symm,and_true,true_and]
  unfold labelValue
  by_cases h₁ : validLabels Λ B
  · by_cases h₂ : validLabels Λ C
    · rw [ite_eq_left (ht.mpr ⟨h₁,h₂⟩),ite_eq_left h₁,ite_eq_left h₂,hl,hr,
        integrate_union hk hu n t X z (subset_disjSum.mp hb).1
          (subset_disjSum.mp hc).1 hL hd.1.1,prod_union hd.2.2]
      ring
    · simp [ht,h₂]
  · simp [ht,h₁]

def labelIntegral (Λ : Region) (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (t : ℝ)
    (X : Edge → CV) (B : Finset Label) :=
  ∫ z in cell Λ, labelValue hk hu n t X B z

lemma label_reads (hb : B ⊆ alphabet Λ) :
    readsSite (B.biUnion (vertices Λ)) (fun z : Disp Λ => labelValue hk hu n t X B z) := by
  rw [vertices_eq]
  exact supported_reads (label_supported hk hu _ _ _ hb)

lemma labelIntegral_union (hb : B ⊆ alphabet Λ) (hc : C ⊆ alphabet Λ)
    (hs : Disjoint (B.biUnion (vertices Λ)) (C.biUnion (vertices Λ))) :
    labelIntegral Λ hk hu n t X (B ∪ C) =
      labelIntegral Λ hk hu n t X B * labelIntegral Λ hk hu n t X C := by
  unfold labelIntegral
  simp_rw [label_union hk hu n t X _ hb hc hs]
  exact site_split hs (label_reads hk hu _ _ _ hb) (label_reads hk hu _ _ _ hc)

def labelInsertion (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (t : ℝ)
    (X : Edge → CV) (x : ↥Λ) (v : V) (B : Finset Label) :=
  withSource x v (fun z => labelValue hk hu n t X B z)

lemma labelInsertion_union (x : ↥Λ) (v : V) (hb : B ⊆ alphabet Λ) (hc : C ⊆ alphabet Λ)
    (hs : Disjoint (B.biUnion (vertices Λ)) (C.biUnion (vertices Λ)))
    (hx : x.val ∈ B.biUnion (vertices Λ)) :
    labelInsertion hk hu n t X x v (B ∪ C) =
      labelInsertion hk hu n t X x v B * labelIntegral Λ hk hu n t X C := by
  unfold labelInsertion withSource labelIntegral
  simp_rw [label_union hk hu n t X _ hb hc hs,← mul_assoc]
  refine site_split hs ?_ (label_reads hk hu _ _ _ hc)
  intro a b he
  have h := label_reads hk hu n t X hb a b he
  simp only [positionFactor,he x hx,h]

lemma labelIntegral_empty (Λ : Region) : labelIntegral Λ hk hu n t X ∅ = 1 := by
  simp [labelIntegral,label_empty,Measure.real,volume_cell]

end Melting.Upper

import Melting.Upper.Disjoint

/-! Pointwise weights before the site integrations. The charge read by
a marked face depends only on its covered edges. -/
noncomputable section
open Orientation MeasureTheory Finset
namespace Melting.Upper

def extend {I A : Type} [DecidableEq I] [Zero A] (S : Finset I) (x : ↥S → A) (i : I) : A :=
  if h : i ∈ S then x ⟨i,h⟩ else 0

def truncate {I A : Type} [DecidableEq I] [Zero A] (S : Finset I) (x : I → A) (i : I) : A :=
  if i ∈ S then x i else 0

variable {Λ : Region} {κ K : ℝ} (hk : 1 ≤ κ) (hu : κ ≤ K)
  (n : ℕ) (t : ℝ) (X : Edge → CV) (z : Disp Λ)

def faceArg (Λ : Region) (X : Edge → CV) := curl (truncate (edges Λ) X)
def noise (z : Disp Λ) (X : Edge → CV) (e : Edge) := liftR (link z e) - X e

def liftProduct (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (t : ℝ) (X : Edge → CV) (z : Disp Λ)
    (L : Finset Face) (S : Finset Edge) (i : Edge → T) :=
  (∏ e ∈ S, kernel t (noise z X e) (i e)) *
    ∏ f ∈ L, globalError hk hu n (curl i f) (faceArg Λ X f)

def integrateLifts (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (t : ℝ) (X : Edge → CV) (z : Disp Λ)
    (L : Finset Face) (S : Finset Edge) :=
  ∫ i : ↥S → T, liftProduct hk hu n t X z L S (extend S i) ∂Measure.count

def validLabels (Λ : Region) (B : Finset Label) := Disjoint (cover Λ B.toLeft) B.toRight
open scoped Classical in
def labelValue (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (t : ℝ) (X : Edge → CV)
    (B : Finset Label) (z : Disp Λ) :=
  if validLabels Λ B then
    integrateLifts hk hu n t X z B.toLeft (cover Λ B.toLeft) *
      ∏ e ∈ B.toRight, deltaEdge t (noise z X e)
  else 0

lemma face_restrict {L : Finset Face} (hl : L ⊆ faces Λ) (f : ↥L) :
    incidence (patchInc Λ L) (fun e : ↥(cover Λ L) => X e) f = faceArg Λ X f := by
  have hz (e) (h : e ∉ edges Λ) : truncate (edges Λ) X e = 0 := by simp [truncate,h]
  have hh := congrFun (patch_curl hl _ hz) f
  simpa only [faceArg,truncate,ite_eq_left (cover_subset _ _ (Subtype.prop _))] using hh

lemma label_eq {B : Finset Label} (hb : B ⊆ alphabet Λ) (hv : validLabels Λ B) :
    labelValue hk hu n t X B z =
      (triangular (subset_disjSum.mp hb).1 B.toRight).value hk hu n t
        (fun e => X e) (fun j => X j) z := by
  classical
  rw [labelValue,ite_eq_left hv,Patch.value,localWeight,integrateLifts]
  congr 1
  · apply integral_congr_ae
    refine Filter.Eventually.of_forall fun i => ?_
    dsimp only
    rw [liftProduct,covered]
    congr 1
    · rw [prod_subtype (cover Λ B.toLeft) (fun _ => Iff.rfl)]
      apply prod_congr rfl
      intro e _
      simp only [extend,dite_eq_left e.prop]
      rfl
    · rw [prod_subtype B.toLeft (fun _ => Iff.rfl)]
      apply prod_congr rfl
      intro f _
      have hh := face_restrict X (subset_disjSum.mp hb).1 f
      rw [← hh]
      rfl
  · exact prod_subtype B.toRight (fun _ => Iff.rfl) _

lemma label_supported {B : Finset Label} (hb : B ⊆ alphabet Λ) :
    SupportedOn (bonds Λ B) (fun z : Disp Λ => labelValue hk hu n t X B z) := by
  classical
  intro z z' h
  by_cases hv : validLabels Λ B
  · dsimp only
    rw [label_eq hk hu _ _ _ _ hb hv,label_eq hk hu _ _ _ _ hb hv]
    exact (triangular (subset_disjSum.mp hb).1 B.toRight).supported hk hu _ _ _ _
      (fun e => (bonds_eq Λ B).symm ▸ mem_union_left _ e.prop)
      (fun e => (bonds_eq Λ B).symm ▸ mem_union_right _ e.prop) _ _ h
  · simp [labelValue,hv]

lemma label_periodic {B : Finset Label} (hb : B ⊆ alphabet Λ) :
    PeriodicSites (fun z : Disp Λ => labelValue hk hu n t X B z) := by
  classical
  intro m z
  by_cases hv : validLabels Λ B
  · dsimp only
    rw [label_eq hk hu _ _ _ _ hb hv,label_eq hk hu _ _ _ _ hb hv]
    exact (triangular (subset_disjSum.mp hb).1 B.toRight).periodic hk hu _ _ _ _ m z
  · simp [labelValue,hv]

lemma label_empty : labelValue hk hu n t X ∅ z = 1 := by
  classical
  have he : cover Λ ∅ = ∅ := by ext; simp [cover]
  have hl : (∅ : Finset Label).toLeft = ∅ := by ext; simp
  have hr : (∅ : Finset Label).toRight = ∅ := by ext; simp
  simp [labelValue,validLabels,integrateLifts,liftProduct,hl,hr,he]

lemma cover_union (Λ : Region) (L M : Finset Face) :
    cover Λ (L ∪ M) = cover Λ L ∪ cover Λ M := by
  ext e
  simp only [cover,mem_filter,mem_union]
  grind

lemma curl_agree {L : Finset Face} {S : Finset Edge}
    (hl : L ⊆ faces Λ) (hs : cover Λ L ⊆ S) (he : S ⊆ edges Λ)
    (x : ↥S → T) (f : Face) (hf : f ∈ L) :
    curl (extend S x) f = curl (extend (cover Λ L) (cut hs x)) f := by
  let y := extend S x
  have hz (e) (h : e ∉ edges Λ) : liftR (vec (y e)) = 0 := by
    have hn : e ∉ S := fun ha => h (he ha)
    simp [y,extend,hn,liftR,vec]
  have hc := congrFun (patch_curl hl _ hz) (⟨f,hf⟩ : ↥L)
  have hp : (fun i : ↥(cover Λ L) => liftR (vec (y i))) =
      liftArray (vec ∘ cut hs x) := by
    funext i
    simp [y,extend,hs i.prop,liftArray,cut]
  rw [hp,patch_integer hl] at hc
  have hq : curl (fun e => liftR (vec (y e))) f = liftR (vec (curl y f)) := by
    unfold curl
    split <;> simp [liftR,vec]
  change liftR (vec (curl (extend (cover Λ L) (cut hs x)) f)) =
    curl (fun e => liftR (vec (y e))) f at hc
  rw [hq] at hc
  simpa [vec,y,Prod.ext_iff] using liftR_inj hc.symm

end Melting.Upper

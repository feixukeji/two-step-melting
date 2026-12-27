import Melting.Upper.Partition
import Mathlib.Analysis.Complex.Basic

/-! Uninserted and single-insertion component sums. -/
noncomputable section
open Finset Melting.Tree
open scoped Classical
namespace Melting.Upper.Components

variable {I X P : Type} [DecidableEq I] [DecidableEq X] [DecidableEq P]
  {σ : I → Finset X} {U : Finset I} {A : Polymer P X} {D : Finset P}
  (H : Components σ U A D)

lemma disjoint_rest {R : Finset P} {i : P} (hr : insert i R ⊆ D)
    (hi : i ∉ R) (hc : A.compatible (insert i R)) :
    Disjoint ((H.body i).biUnion σ) ((R.biUnion H.body).biUnion σ) := by
  rw [← H.sites _ (hr (mem_insert_self _ _))]
  apply (disjoint_biUnion_right _ _ _).mpr
  intro a ha
  obtain ⟨j,hj,ha⟩ := mem_biUnion.mp ha
  have hs := hc i (mem_insert_self _ _) j (mem_insert_of_mem hj) (by rintro rfl; contradiction)
  rw [H.sites _ (hr (mem_insert_of_mem hj))] at hs
  exact hs.mono_right (subset_biUnion_of_mem _ ha)

theorem factor_parts (W : Finset I → ℝ) (h₀ : W ∅ = 1)
    (hm : ∀ B ⊆ U, ∀ C ⊆ U, Disjoint (B.biUnion σ) (C.biUnion σ) → W (B ∪ C) = W B * W C)
    (R : Finset P) (hr : R ⊆ D) (hc : A.compatible R) :
    W (R.biUnion H.body) = ∏ i ∈ R, W (H.body i) := by
  induction R using Finset.induction_on with
  | empty => simpa
  | @insert i R hi ih =>
    obtain ⟨h₁,h₂⟩ := insert_subset_iff.mp hr
    have hc' : A.compatible R := fun j hj k hk =>
      hc j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)
    rw [biUnion_insert,prod_insert hi,hm _ (H.present _ h₁) _
      (biUnion_subset.mpr fun j hj => H.present _ (h₂ hj))
      (H.disjoint_rest hr hi hc),ih h₂ hc']

theorem denominator (W : Finset I → ℝ) (h₀ : W ∅ = 1)
    (hm : ∀ B ⊆ U, ∀ C ⊆ U, Disjoint (B.biUnion σ) (C.biUnion σ) → W (B ∪ C) = W B * W C) :
    ∑ S ∈ U.powerset, W S = A.Z (W ∘ H.body) D :=
  H.group_sum W (fun R => ∏ i ∈ R, W (H.body i)) (H.factor_parts W h₀ hm)

omit [DecidableEq I] [DecidableEq X] [DecidableEq P] in
private lemma root_unique {x : X} {R : Finset P} (hc : A.compatible R)
    {i : P} (hi : i ∈ R) (hx : x ∈ A.sites i) :
    ∀ j ∈ R, x ∈ A.sites j → j = i := by
  intro j hj hx'
  exact by_contra fun hn => disjoint_left.mp (hc j hj i hi hn) hx' hx

private def rootTerm (A : Polymer P X) (x : X) (v : P → ℂ) (w : P → ℝ)
    (R : Finset P) (i : P) : ℂ :=
  if i ∈ R ∧ x ∈ A.sites i then v i * ((∏ j ∈ R.erase i, w j : ℝ):ℂ) else 0

omit [DecidableEq I] in
private lemma sum_root {i : P} (hi : i ∈ D) (x : X) (hx : x ∈ A.sites i)
    (v : P → ℂ) (w : P → ℝ) :
    (∑ R ∈ D.powerset, if A.compatible R then rootTerm A x v w R i else 0) =
    v i * (A.Z w (A.away D i):ℂ) := by
  have hi' : i ∉ A.away D i := fun h => disjoint_left.mp (mem_filter.mp h).2 hx hx
  have h₁ (R : Finset P) : (if A.compatible R then rootTerm A x v w R i else 0) =
      if i ∈ R ∧ A.compatible R then v i * ((∏ j ∈ R.erase i, w j : ℝ):ℂ) else 0 := by
    by_cases h : A.compatible R <;> simp [rootTerm,h,hx]
  have h₂ : (A.Z w (A.away D i):ℂ) =
      ∑ R ∈ (A.away D i).powerset.filter A.compatible, ((∏ j ∈ R, w j : ℝ):ℂ) := by
    rw [Polymer.Z,Complex.ofReal_sum,sum_filter]
    apply sum_congr rfl
    intro R _
    by_cases h : A.compatible R <;> simp [Polymer.term,h]
  simp_rw [h₁]
  rw [← sum_filter,h₂,mul_sum]
  symm
  apply sum_bij (fun R _ => insert i R)
  · intro R h
    obtain ⟨hr,hc⟩ := mem_filter.mp h
    have hr' := mem_powerset.mp hr
    have hne := notMem_mono hr' hi'
    exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi (hr'.trans (filter_subset _ _))),
      mem_insert_self _ _, (A.compat_insert R i hne).mpr ⟨hc,fun j hj => (mem_filter.mp (hr' hj)).2⟩⟩
  · intro B hb C hc he
    have hB := notMem_mono (mem_powerset.mp (mem_filter.mp hb).1) hi'
    have hC := notMem_mono (mem_powerset.mp (mem_filter.mp hc).1) hi'
    simpa [hB,hC] using congrArg (fun S => S.erase i) he
  · intro S hs
    obtain ⟨hd,hiS,hc⟩ := mem_filter.mp hs
    have hb : S.erase i ⊆ A.away D i := by
      intro j hj
      obtain ⟨hn,hj'⟩ := mem_erase.mp hj
      exact mem_filter.mpr ⟨mem_powerset.mp hd hj',hc i hiS j hj' hn.symm⟩
    refine ⟨S.erase i,mem_filter.mpr ⟨mem_powerset.mpr hb,?_⟩,insert_erase hiS⟩
    exact fun j hj k hk => hc _ (mem_of_mem_erase hj) _ (mem_of_mem_erase hk)
  · intro S hs
    have hS := notMem_mono (mem_powerset.mp (mem_filter.mp hs).1) hi'
    simp [hS]

theorem numerator (x : X) (W : Finset I → ℝ) (V : Finset I → ℂ) (h₀ : W ∅ = 1)
    (hm : ∀ B ⊆ U, ∀ C ⊆ U, Disjoint (B.biUnion σ) (C.biUnion σ) → W (B ∪ C) = W B * W C)
    (hz : ∀ B ⊆ U, x ∉ B.biUnion σ → V B = 0)
    (hv : ∀ B ⊆ U, ∀ C ⊆ U, Disjoint (B.biUnion σ) (C.biUnion σ) →
      x ∈ B.biUnion σ → V (B ∪ C) = V B * W C) :
    (∑ S ∈ U.powerset, V S) =
      ∑ i ∈ A.atSite D x, V (H.body i) * (A.Z (W ∘ H.body) (A.away D i):ℂ) := by
  let f := fun R => ∑ i ∈ A.atSite D x, rootTerm A x (V ∘ H.body) (W ∘ H.body) R i
  have hR (R : Finset P) (hr : R ⊆ D) (hc : A.compatible R) :
      V (R.biUnion H.body) = f R := by
    unfold f
    by_cases he : ∃ i ∈ R, x ∈ A.sites i
    · obtain ⟨i,hi,hx⟩ := he
      rw [sum_eq_single_of_mem i (show i ∈ A.atSite D x from mem_filter.mpr ⟨hr hi,hx⟩)]
      · let S := R.erase i
        have hS : S ⊆ D := (erase_subset i R).trans hr
        have he : insert i S = R := insert_erase hi
        have hsplit : R.biUnion H.body = H.body i ∪ S.biUnion H.body :=
          (congrArg (fun U => U.biUnion H.body) he.symm).trans biUnion_insert
        have hc' : A.compatible S :=
          fun j hj k hk => hc _ (mem_of_mem_erase hj) _ (mem_of_mem_erase hk)
        have hd := H.disjoint_rest (i := i) (R := S) (by rwa [he]) (notMem_erase _ _) (by rwa [he])
        have hxi : x ∈ (H.body i).biUnion σ := by rwa [← H.sites i (hr hi)]
        rw [hsplit,hv _ (H.present _ (hr hi)) _ (biUnion_subset.mpr fun j hj =>
          H.present _ (hS hj)) hd hxi,H.factor_parts W h₀ hm S hS hc']
        simp [rootTerm,hi,hx,S]
      · intro j hj hn
        have hj' := (mem_filter.mp hj).2
        have hne : j ∉ R := fun h => hn (root_unique hc hi hx j h hj')
        simp [rootTerm,hne]
    · push Not at he
      have hsub := biUnion_subset.mpr fun i hi => H.present i (hr hi)
      have hne : x ∉ (R.biUnion H.body).biUnion σ := by
        intro hx
        obtain ⟨a,ha,hxa⟩ := mem_biUnion.mp hx
        obtain ⟨i,hi,hai⟩ := mem_biUnion.mp ha
        apply he i hi
        rw [H.sites _ (hr hi)]
        exact mem_biUnion.mpr ⟨a,hai,hxa⟩
      rw [hz _ hsub hne]
      symm
      exact sum_eq_zero fun i _ => ite_eq_right (fun hh => he i hh.1 hh.2)
  rw [H.group_sum V f hR]
  unfold f
  rw [← sum_filter,sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_filter]
  exact sum_root (mem_filter.mp hi).1 x (mem_filter.mp hi).2 _ _

end Melting.Upper.Components

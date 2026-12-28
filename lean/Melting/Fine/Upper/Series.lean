import Melting.Fine.Upper.Payment

/-! Remove the finite current cutoff. A second copy of the source
absorbs the linear tilt on the marked bonds by Cauchy-Schwarz. -/
noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Fine.Upper

variable {Λ : Region} {d p a b : ℝ} {U : Edge → V} {g : Edge → ℝ}

def spread (j : Slip Λ) : Flow := fun e => if he : e ∈ edges Λ then j ⟨e,he⟩ else 0
lemma spread_inj (Λ : Region) : Function.Injective (spread (Λ := Λ)) := by
  intro i j h
  funext e; simpa [spread,e.property] using congrFun h e.val
lemma spread_out (j : Slip Λ) (e) (he : e ∉ edges Λ) : spread j e = 0 := by simp [spread,he]
lemma spread_id (j : Flow) (hj : ∀ e ∉ edges Λ, j e = 0) :
    spread (Λ := Λ) (fun e => j e) = j := by
  funext e; by_cases he : e ∈ edges Λ <;> simp [spread,he,hj]

def charge (Λ : Region) (p : ℝ) (g : Edge → ℝ) :=
  12*131072*activity p * ∑ e ∈ edges Λ, g e^2

lemma Local.gas (h : Local Λ d U g) (hp : 9 ≤ p) (J : Finset Flow)
    (hj : ∀ j ∈ J, Allowed Λ j) :
    ∃ I : Finset Flow, J ⊆ I ∧ (∀ j ∈ I, Allowed Λ j) ∧
      Gas (edges Λ) p d (activity p) (row U) (variation g) I := by
  let D := J.biUnion fun j => (edges Λ).image j
  let B := insert 0 (D ∪ D.image Neg.neg)
  let F := Fintype.piFinset (fun _ : ↥(edges Λ) => B)
  let I := (F.image (spread (Λ := Λ))).filter (Allowed Λ)
  have he (j : Flow) : j ∈ I ↔ Allowed Λ j ∧ ∀ e ∈ edges Λ, j e ∈ B := by
    refine ⟨fun hj => ⟨(mem_filter.mp hj).2,?_⟩,?_⟩
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp (mem_filter.mp hj).1
      intro e he
      simpa [spread,he] using (Fintype.mem_piFinset.mp hk ⟨e,he⟩)
    · rintro ⟨ha,hb⟩
      exact mem_filter.mpr ⟨mem_image.mpr ⟨_,Fintype.mem_piFinset.mpr (fun e =>
        hb _ e.property),spread_id _ ha.1⟩,ha⟩
  have hn (v) (hv : v ∈ B) : -v ∈ B := by
    rcases mem_insert.mp hv with rfl|hv
    · simp [B]
    rcases mem_union.mp hv with hv|hv
    · exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hv))
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    rw [neg_neg]; exact mem_insert_of_mem (mem_union_left _ hu)
  refine ⟨I,fun j hj' => (he j).mpr ⟨hj _ hj',fun e ha =>
    mem_insert_of_mem (mem_union_left _ (mem_biUnion.mpr
      ⟨j,hj',mem_image_of_mem j ha⟩))⟩,fun _ hi => (mem_filter.mp hi).2,
    price_sum hp,fun _ ha _ hi => h.piece ha (mem_filter.mp hi).2,h.alt,
    fun e v => by simp [row],fun e => by simp [row],?_,?_⟩
  · intro A j hi ha
    have ht := (he j).mp hi
    apply (he _).mpr
    refine ⟨ht.1.flip ha,fun e hh => ?_⟩
    unfold flip; split; exact hn _ (ht.2 _ hh); exact ht.2 _ hh
  · intro A j hi ha
    have ht := (he j).mp hi
    apply (he _).mpr
    refine ⟨ht.1.off ha,fun e hh => ?_⟩
    unfold Hot.off; split; exact mem_insert_self _ _; exact ht.2 _ hh

def entry (Λ : Region) (f : Flow → ℝ) (j : Flow) := if Allowed Λ j then f j else 0
def series (Λ : Region) (f : Flow → ℝ) := ∑' j, entry Λ f j

lemma series_spread (Λ : Region) (f : Flow → ℝ) :
    (∑' j : Slip Λ, entry Λ f (spread j)) = series Λ f := by
  apply (spread_inj Λ).tsum_eq
  intro j hj
  have h : Allowed Λ j := by_contra fun h => hj (ite_eq_right h)
  exact ⟨_,spread_id j h.1⟩

lemma partial_le {f : Flow → ℝ} (hf : ∀ j, 0 ≤ f j) (hs : Summable (entry Λ f))
    {I : Finset Flow} (hi : ∀ j ∈ I, Allowed Λ j) :
    ∑ j ∈ I, f j ≤ series Λ f := by
  rw [sum_congr rfl (g := entry Λ f) (fun j hj => (ite_eq_left (hi j hj)).symm)]
  exact hs.sum_le_tsum _ fun j _ => by unfold entry; split; exact hf j; exact le_rfl

lemma series_le {f : Flow → ℝ} {C : ℝ} (hf : ∀ j, 0 ≤ f j)
    (h : ∀ I : Finset Flow, (∀ j ∈ I, Allowed Λ j) → (∑ j ∈ I, f j) ≤ C) :
    series Λ f ≤ C := by
  apply Real.tsum_le_of_sum_le
  · intro j; unfold entry; split; exact hf j; exact le_rfl
  · intro I
    simp only [entry,← sum_filter]
    exact h _ fun _ hj => (mem_filter.mp hj).2

def shifted (E : SetE) (p : ℝ) (F : Edge → V) (j : Flow) :=
  ∏ e ∈ E, exp (-p * (((j e).1-(F e).1)^2 + ((j e).2-(F e).2)^2))

def normSq (E : SetE) (F : Edge → V) := ∑ e ∈ E, ((F e).1^2+(F e).2^2)

lemma shifted_zero (E p) : shifted E p 0 = wt E p := by
  funext j; simp [shifted,wt,price,length]
lemma shifted_nn (E p F j) : 0 ≤ shifted E p F j := prod_nonneg fun _ _ => (exp_pos _).le

lemma shifted_sq (E p F j) :
    shifted E p F j ^ 2 = exp (2*p*normSq E F) * wt E p j * shifted E p (2 • F) j := by
  rw [shifted,shifted,wt,normSq,mul_sum,exp_sum,← prod_mul_distrib,← prod_mul_distrib,
    ← prod_pow]
  apply prod_congr rfl
  intro e _
  rw [price,length,← exp_add,← exp_add,← exp_nat_mul]
  congr 1
  simp [two_smul]; ring

def num (Λ : Region) (p a b : ℝ) (U F : Edge → V) (j : Flow) :=
  shifted (edges Λ) p F j * damp a (b - phaseSum (edges Λ) (row U) j)
lemma num_nn (Λ p a b U F j) : 0 ≤ num Λ p a b U F j :=
  mul_nonneg (shifted_nn _ _ _ _) (damp_nn _ _)

end Melting.Fine.Upper

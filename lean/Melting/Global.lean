import Melting.Local

noncomputable section
open Orientation Real Function
namespace Melting

private lemma overlap_sum {I J : Type} [DecidableEq J] (A : Finset I) (B : Finset J)
    (D : I → Finset J) (v : J → ℝ) (hv : ∀ j, 0 ≤ v j)
    (hout : ∀ i ∈ A, ∀ j ∈ D i, j ∉ B → v j = 0)
    (h : ∀ j, (A.filter fun i => j ∈ D i).card ≤ 6) :
    (∑ i ∈ A, ∑ j ∈ D i, v j) ≤ 6 * ∑ j ∈ B, v j := by
  classical
  have he (i) (hi : i ∈ A) :
      (∑ j ∈ D i, v j) = ∑ j ∈ B, if j ∈ D i then v j else 0 := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_subset (fun j hj => (Finset.mem_filter.mp hj).2) ?_
    exact fun j hj hm => hout i hi j hj (fun hb => hm (Finset.mem_filter.mpr ⟨hb,hj⟩))
  rw [Finset.sum_congr rfl he,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h j) (hv j)

variable {Λ : Region} {X : Edge → V} {s : Edge → ℝ}

def total (Λ : Region) (X : Edge → V) (s : Edge → ℝ) :=
  (∑ e ∈ edges Λ, P X e ^ 2) + (∑ f ∈ faces Λ, Orientation.sq (localQ X s f)) +
  ∑ f ∈ faces Λ, curl s f ^ 2

lemma inactive_faceCost (hx : ∀ e, e ∉ edges Λ → X e = 0)
    (hs : ∀ e, e ∉ edges Λ → s e = 0) (f : Face) (hf : f ∉ faces Λ) :
    faceCost X s f = 0 := by
  have hq : localQ X s f = 0 := by
    rw [localQ_center,inactive_curl _ (Λ := Λ) (fun e he => by simp [hx _ he,hs _ he]) f hf,
      neg_zero]
  rw [faceCost,hq,inactive_curl _ hs _ hf]
  rcases f with ⟨x,k⟩
  cases k
  · simp only [face_down,not_or] at hf
    simp [incidence,P,dot,hx _ (show (x+a,1) ∉ edges Λ by
      simp [edge_mem_iff,head,tail,add_right_comm x a b,hf]),
      hx _ (show (x+b,0) ∉ edges Λ by simp [edge_mem_iff,head,tail,hf]),
      hx _ (show (x,2) ∉ edges Λ by simp [edge_mem_iff,head,tail,hf])]
  · simp only [face_up,not_or] at hf
    simp [incidence,P,dot,hx _ (show (x,0) ∉ edges Λ by simp [edge_mem_iff,head,tail,hf]),
      hx _ (show (x,1) ∉ edges Λ by simp [edge_mem_iff,head,tail,hf]),
      hx _ (show (x,2) ∉ edges Λ by simp [edge_mem_iff,head,tail,hf])]

lemma cost_sum (hx : ∀ e, e ∉ edges Λ → X e = 0) (s : Edge → ℝ) :
    (∑ f ∈ faces Λ, faceCost X s f) ≤ 2 * total Λ X s := by
  let u := fun e => P X e ^ 2
  have hu : HasFiniteSupport u := (edges Λ).finite_toSet.subset fun e he =>
    by_contra fun h => he (by simp [u,P,dot,hx e h])
  have hfin := finite_incidence hu hu.neg
  have h := sum_incidence hu hu.neg
  let D := faces Λ ∪ hfin.toFinset
  rw [finsum_eq_sum_of_support_subset _ (s := D) (fun f hf =>
        Finset.mem_union_right _ (hfin.mem_toFinset.mpr hf)),
      finsum_eq_sum_of_support_subset _ (s := edges Λ) (fun e he =>
        by_contra fun he' => he (by simp [u,P,dot,hx e he']))] at h
  have hi : (∑ f ∈ faces Λ, incidence u (-u) f) ≤ ∑ f ∈ D, incidence u (-u) f := by
    apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    intros; unfold incidence u; split <;> simp only [Pi.neg_apply,sub_neg_eq_add] <;> positivity
  have ht := hi.trans_eq h
  simp only [Pi.neg_apply,sub_neg_eq_add,Finset.sum_add_distrib,u] at ht
  change (∑ f ∈ faces Λ, incidence (fun e => P X e ^ 2) (fun e => -(P X e ^ 2)) f) ≤
    (∑ e ∈ edges Λ, P X e ^ 2) + (∑ e ∈ edges Λ, P X e ^ 2) at ht
  simp only [faceCost,total,Finset.sum_add_distrib]
  linarith only [ht,Finset.sum_nonneg (s := faces Λ) (fun f _ => sq_nonneg' (localQ X s f)),
    Finset.sum_nonneg (s := faces Λ) (fun f _ => sq_nonneg (curl s f))]

lemma star_sum (hx : ∀ e, e ∉ edges Λ → X e = 0)
    (hs : ∀ e, e ∉ edges Λ → s e = 0) (D : Finset T) :
    (∑ x ∈ D, starCost X s x) ≤ 12 * total Λ X s := by
  apply le_trans (overlap_sum D (faces Λ) starFaces (faceCost X s) (faceCost_nonneg _ _)
    (fun _ _ f _ => inactive_faceCost hx hs f) ?_)
  · linarith only [cost_sum hx s]
  · rintro ⟨y,k⟩
    apply le_trans _ (card_six y (y+a) (y+b) (y+b+a) (y+b) (y+a))
    apply Finset.card_le_card
    intro x h
    have hm := (Finset.mem_filter.mp h).2
    simp only [starFaces,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
      eq_sub_iff_add_eq] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases hm with h|h|h|h|h|h <;> simp [← h.1]

lemma endpoint_sum (hx : ∀ e, e ∉ edges Λ → X e = 0)
    (hs : ∀ e, e ∉ edges Λ → s e = 0) (D : Finset Edge)
    (i : Edge → T) (hi : ∀ e, e ∈ starEdges (i e)) :
    (∑ e ∈ D, starCost X s (i e)) ≤ 72 * total Λ X s := by
  have h := overlap_sum D (D.image i) (fun e => {i e}) (starCost X s) (starCost_nonneg _ _)
    (fun e he x hx hn => False.elim (hn (Finset.mem_image.mpr
      ⟨e,he,(Finset.mem_singleton.mp hx).symm⟩))) (by
      intro x
      apply le_trans _ (star_size x).le
      apply Finset.card_le_card
      intro e he
      rw [Finset.mem_singleton.mp (Finset.mem_filter.mp he).2]
      exact hi e)
  simp only [Finset.sum_singleton] at h
  linarith only [h,star_sum hx hs (D.image i)]

/-- (6) on arbitrary partial sums, including all exterior stars. -/
theorem gradient_estimate (hx : ∀ e, e ∉ edges Λ → X e = 0)
    (hs : ∀ e, e ∉ edges Λ → s e = 0) (D : Finset Edge) :
    (∑ e ∈ D, g X s e ^ 2) ≤ 518400 * total Λ X s := by
  have h := Finset.sum_le_sum (s := D) (fun e _ => g_bound X s e)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
  linarith only [h,endpoint_sum hx hs D tail (fun e => (star_end _ _).mpr (.inl rfl)),
    endpoint_sum hx hs D head (fun e => (star_end _ _).mpr (.inr rfl))]

theorem fluctuation_estimate (hx : ∀ e, e ∉ edges Λ → X e = 0)
    (hs : ∀ e, e ∉ edges Λ → s e = 0) (D : Finset Edge)
    (i : Edge → T) (hi : ∀ e, e ∈ starEdges (i e)) :
    (∑ e ∈ D, (endpoint X s e (i e) - angle X s (i e))^2) ≤ 129600 * total Λ X s := by
  have h := Finset.sum_le_sum (s := D) (fun e _ => endpoint_bound X s (i e) e (hi e))
  rw [← Finset.mul_sum] at h
  linarith only [h,endpoint_sum hx hs D i hi]

end Melting

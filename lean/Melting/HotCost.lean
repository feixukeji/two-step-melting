import Melting.Global

/-! The independent-bond quadratic upper estimate in §7.1. -/
noncomputable section
open Orientation Real Function
namespace Melting.Hot

private lemma three (a b c : ℝ) :
    (a+b-c)^2 ≤ 3*(a^2+b^2+c^2) := by
  linarith only [sq_nonneg (a-b),sq_nonneg (a+c),sq_nonneg (b+c)]

private lemma threeV (a b c : V) :
    Orientation.sq (a+b-c) ≤ 3*(Orientation.sq a+Orientation.sq b+Orientation.sq c) := by
  simp only [Orientation.sq,dot,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  linarith only [three a.1 b.1 c.1,three a.2 b.2 c.2]

private lemma twoV (a b : V) :
    Orientation.sq (a+b) ≤ 2*(Orientation.sq a + Orientation.sq b) := by
  simp only [Orientation.sq,dot,Prod.fst_add,Prod.snd_add]
  linarith only [sq_nonneg (a.1-b.1),sq_nonneg (a.2-b.2)]

lemma incidence_bound {Λ : Region} (v : Edge → ℝ) (hn : ∀ e, 0 ≤ v e)
    (hv : ∀ e, e ∉ edges Λ → v e = 0) :
    (∑ f ∈ faces Λ, incidence v (-v) f) ≤ 2 * ∑ e ∈ edges Λ, v e := by
  have h : HasFiniteSupport v := (edges Λ).finite_toSet.subset fun e he =>
    by_contra fun h => he (hv e h)
  have hfin := finite_incidence h h.neg
  have ht := sum_incidence h h.neg
  let D := faces Λ ∪ hfin.toFinset
  rw [finsum_eq_sum_of_support_subset _ (s := D) (fun f hf =>
        Finset.mem_union_right _ (hfin.mem_toFinset.mpr hf)),
      finsum_eq_sum_of_support_subset _ (s := edges Λ) (fun e he =>
        by_contra fun he' => he (by simp [hv e he']))] at ht
  simp only [Pi.neg_apply,sub_neg_eq_add,Finset.sum_add_distrib] at ht
  rw [two_mul,← ht]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
  intro f _ _
  unfold incidence
  split <;> simp only [Pi.neg_apply,sub_neg_eq_add] <;> exact
    add_nonneg (add_nonneg (hn _) (hn _)) (hn _)

variable {Λ : Region} {X : Edge → V} {s : Edge → ℝ}

lemma curl_bound (hs : ∀ e, e ∉ edges Λ → s e = 0) :
    (∑ f ∈ faces Λ, curl s f ^ 2) ≤ 6 * ∑ e ∈ edges Λ, s e ^ 2 := by
  have h := incidence_bound (Λ := Λ) (fun e => s e ^ 2) (fun _ => sq_nonneg _)
    (fun e he => by simp [hs _ he])
  apply le_trans _ (show 3 * _ ≤ 6 * ∑ e ∈ edges Λ, s e ^ 2 from
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  rintro ⟨x,k⟩ _
  cases k
  · simpa [curl,incidence,sub_neg_eq_add,sub_eq_add_neg] using
      three (s (x+a,1)) (-s (x+b,0)) (s (x,2))
  · simpa [curl,incidence] using three (s (x,0)) (s (x,2)) (s (x,1))

lemma curl_boundV (hx : ∀ e, e ∉ edges Λ → X e = 0) :
    (∑ f ∈ faces Λ, Orientation.sq (curl X f)) ≤
      6 * ∑ e ∈ edges Λ, Orientation.sq (X e) := by
  have h := incidence_bound (Λ := Λ) (fun e => Orientation.sq (X e)) (fun _ => sq_nonneg' _)
    (fun e he => by simp [hx _ he])
  apply le_trans _ (show 3 * _ ≤ 6 * ∑ e ∈ edges Λ, Orientation.sq (X e) from
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  rintro ⟨x,k⟩ _
  cases k
  · have hn (v : V) : Orientation.sq (-v) = Orientation.sq v := by simp [Orientation.sq,dot]
    simpa [curl,incidence,sub_eq_add_neg,hn] using
      threeV (X (x+a,1)) (-X (x+b,0)) (X (x,2))
  · simpa [curl,incidence] using threeV (X (x,0)) (X (x,2)) (X (x,1))

lemma q_point (X : Edge → V) (s : Edge → ℝ) (f : Face) :
    Orientation.sq (localQ X s f) ≤ 2 * Orientation.sq (curl X f) +
      18 * incidence (fun e => s e ^ 2) (-(fun e => s e ^ 2)) f := by
  have hn (v : V) : Orientation.sq (-v) = Orientation.sq v := by simp [Orientation.sq,dot]
  rw [show localQ X s f = -curl X f + (localQ X s f + curl X f) by abel]
  apply (twoV _ _).trans
  rw [hn]
  suffices h : Orientation.sq (localQ X s f + curl X f) ≤
      9 * incidence (fun e => s e ^ 2) (-(fun e => s e ^ 2)) f by linarith
  have h₃ := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rcases f with ⟨x,k⟩
  cases k
  · rw [localQ_down]
    have h : Orientation.sq (localQ X s (x,false) + curl X (x,false)) =
        3*(s (x+b,0)-s (x+a,1))^2 := by
      rw [localQ_down]; simp [Orientation.sq,dot,curl]
      linear_combination (s (x+b,0)-s (x+a,1))^2 * h₃
    rw [← localQ_down,h]
    simp [incidence]
    linarith only [sq_nonneg (s (x+b,0)+s (x+a,1)),sq_nonneg (s (x+b,0)),
      sq_nonneg (s (x+a,1)),sq_nonneg (s (x,2))]
  · let x₀ := s (x,0)
    let x₁ := s (x,1)
    let x₂ := s (x,2)
    have h : Orientation.sq (localQ X s (x,true) + curl X (x,true)) =
        3*(x₀^2+(x₁-x₂)^2-x₀*(x₁-x₂)) := by
      rw [localQ_up]; simp [Orientation.sq,dot,curl,x₀,x₁,x₂]
      linear_combination (s (x,0)-(s (x,1)-s (x,2))/2)^2 * h₃
    rw [h]
    simp only [incidence,↓reduceIte,Pi.neg_apply,sub_neg_eq_add]
    change 3*(x₀^2+(x₁-x₂)^2-x₀*(x₁-x₂)) ≤ 9*(x₀^2+x₂^2+x₁^2)
    linarith only [sq_nonneg (x₀+(x₁-x₂)),sq_nonneg (x₁+x₂),sq_nonneg x₀]

lemma q_bound (hx : ∀ e, e ∉ edges Λ → X e = 0) (hs : ∀ e, e ∉ edges Λ → s e = 0) :
    (∑ f ∈ faces Λ, Orientation.sq (localQ X s f)) ≤
      12 * (∑ e ∈ edges Λ, Orientation.sq (X e)) + 36 * ∑ e ∈ edges Λ, s e^2 := by
  have h := Finset.sum_le_sum (s := faces Λ) fun f _ => q_point X s f
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
  linarith only [h,curl_boundV hx,incidence_bound (Λ := Λ) (fun e => s e^2)
    (fun _ => sq_nonneg _) (fun e he => by simp [hs _ he])]

theorem hotcomp (hx : ∀ e, e ∉ edges Λ → X e = 0) (hs : ∀ e, e ∉ edges Λ → s e = 0)
    {β w E : ℝ} (hb : 0 < β) (hw : 0 < w) (hE : 0 < E) (n : T → ℝ) :
    β * action Λ w E (liftX n X) (liftS n s) ≤ β * (1+96*w+12*E) / 2 *
      ((∑ e ∈ edges Λ, Orientation.sq (X e)) + ∑ e ∈ edges Λ, s e^2) := by
  have hp : (∑ e ∈ edges Λ, P X e ^ 2) ≤ ∑ e ∈ edges Λ, Orientation.sq (X e) := by
    apply Finset.sum_le_sum
    intro e _
    have hd := dir_unit e
    simp [P,Orientation.sq,dot,J] at hd ⊢
    linarith only [congrArg (fun z => z*((X e).1^2+(X e).2^2)) hd,
      sq_nonneg ((dir e).1*(X e).2-(dir e).2*(X e).1)]
  have hn := Finset.sum_nonneg (s := edges Λ) fun e _ => sq_nonneg' (X e)
  have ht := Finset.sum_nonneg (s := edges Λ) fun e _ => sq_nonneg (s e)
  rw [lift_action,action,mul_div_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hb.le
  linarith only [hp,ht,mul_le_mul_of_nonneg_left (q_bound hx hs) hw.le,
    mul_le_mul_of_nonneg_left (curl_bound hs) hE.le,mul_nonneg hE.le hn,
    mul_nonneg hw.le hn,mul_nonneg hw.le ht]

end Melting.Hot

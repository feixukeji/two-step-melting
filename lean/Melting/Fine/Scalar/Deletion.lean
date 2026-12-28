import Melting.Fine.Upper.Parts

/-! The partition sum of a complex edge expansion stays away from zero
when an edge is deleted. The proof uses only separation and the
absolute size of the activities of connected sets. -/
noncomputable section
open Orientation Finset Melting.Hot
open scoped Classical
namespace Melting.Fine.Scalar.Gas
open Upper (Connected Piece parts part_mem piece_exists SetE)

def hood (A : SetE) := A.biUnion neighbors
def Far (A B : SetE) := ∀ e ∈ A, ∀ f ∈ B, f ∉ neighbors e
def series (w : SetE → ℂ) (S : SetE) := ∑ A ∈ S.powerset, w A
def touching (S : SetE) (e : Edge) := (parts S).filter (fun A => e ∈ A)
def small := (1/32768:ℝ)/ (32*2^12)

structure Good (w : SetE → ℂ) (S : SetE) : Prop where
  empty : w ∅ = 1
  split : ∀ A ⊆ S, ∀ B ⊆ S, Far A B → w (A ∪ B) = w A * w B
  bound : ∀ A ⊆ S, ‖w A‖ ≤ small ^ A.card

variable {A B S D : SetE} {e : Edge} {w : SetE → ℂ}

lemma self_neighbor (e : Edge) : e ∈ neighbors e :=
  mem_union_left _ ((star_end _ _).mpr (.inl rfl))

lemma Far.disjoint (h : Far A B) : Disjoint A B :=
  disjoint_left.mpr fun e he hf => h e he e hf (self_neighbor e)

lemma Far.symm (h : Far A B) : Far B A :=
  fun f hf e he hh => h e he f hf (neighbor_symm hh)

lemma hood_size (A : SetE) : (hood A).card ≤ 12*A.card := by
  apply card_biUnion_le.trans
  have h (e) (_ : e ∈ A) : (neighbors e).card ≤ 12 :=
    (card_union_le _ _).trans (by rw [star_size,star_size])
  simpa [mul_comm] using sum_le_sum h

lemma far_iff : B ⊆ S \ hood A ↔ B ⊆ S ∧ Far A B := by
  constructor
  · intro h
    exact ⟨h.trans sdiff_subset,fun i hi j hj hh =>
      (mem_sdiff.mp (h hj)).2 (mem_biUnion.mpr ⟨i,hi,hh⟩)⟩
  · rintro ⟨h,hf⟩ j hj
    exact mem_sdiff.mpr ⟨h hj,fun hh => by
      obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hh; exact hf _ hi _ hj ht⟩

lemma Good.mono (h : Good w S) (hs : D ⊆ S) : Good w D :=
  ⟨h.empty,fun _ ha _ hb => h.split _ (ha.trans hs) _ (hb.trans hs),
    fun _ ha => h.bound _ (ha.trans hs)⟩

lemma piece_equiv (hc : Connected A) (h : Far A B) : Piece (A ∪ B) A := by
  refine ⟨hc,subset_union_left,fun e he i hi hh => ?_⟩
  exact (mem_union.mp he).resolve_right fun hb => h _ hi _ hb hh

lemma rest_far (h : Piece D A) : Far A (D \ A) := by
  intro i hi j hj hh
  exact (mem_sdiff.mp hj).2 (h.2.2 _ (mem_sdiff.mp hj).1 _ hi hh)

lemma touch_iff : A ∈ touching S e ↔ (A ⊆ S ∧ Connected A) ∧ e ∈ A := by
  rw [touching,mem_filter,part_mem]

lemma Good.recur (h : Good w S) (e : Edge) :
    series w S = series w (S.erase e) +
      ∑ A ∈ touching S e, w A * series w (S \ hood A) := by
  have h₀ : (S.erase e).powerset = S.powerset.filter fun A => e ∉ A := by
    ext A; simp [subset_erase]
  have he : (∑ D ∈ S.powerset with e ∈ D, w D) =
      ∑ A ∈ touching S e, w A * series w (S \ hood A) := by
    symm
    simp only [series,mul_sum]
    rw [sum_sigma']
    apply sum_bij (fun q _ => q.1 ∪ q.2)
    · rintro ⟨A,B⟩ hq
      obtain ⟨ha,hb⟩ := mem_sigma.mp hq
      obtain ⟨⟨hs,_⟩,he⟩ := touch_iff.mp ha
      exact mem_filter.mpr ⟨mem_powerset.mpr
        (union_subset hs ((mem_powerset.mp hb).trans sdiff_subset)),mem_union_left _ he⟩
    · rintro ⟨A,B⟩ hp ⟨C,D⟩ hq (hh : A ∪ B = C ∪ D)
      obtain ⟨ha,hb⟩ := mem_sigma.mp hp
      obtain ⟨hc,hd⟩ := mem_sigma.mp hq
      obtain ⟨⟨_,h₁⟩,he⟩ := touch_iff.mp ha
      obtain ⟨⟨_,h₂⟩,hf⟩ := touch_iff.mp hc
      have h₃ := (far_iff.mp (mem_powerset.mp hb)).2
      have h₄ := (far_iff.mp (mem_powerset.mp hd)).2
      have hu := piece_equiv h₁ h₃
      rw [hh] at hu
      have hac := hu.eq (piece_equiv h₂ h₄) he hf
      subst C
      have hbd : B = D := by
        ext i
        by_cases hi : i ∈ A
        · exact iff_of_false (disjoint_left.mp h₃.disjoint hi) (disjoint_left.mp h₄.disjoint hi)
        simpa [hi] using congrArg (fun s : SetE => i ∈ s) hh
      subst D
      rfl
    · intro D hd
      obtain ⟨hs,hde⟩ := mem_filter.mp hd
      obtain ⟨A,hA,he⟩ := piece_exists hde
      have hs' := mem_powerset.mp hs
      exact ⟨⟨A,D \ A⟩,mem_sigma.mpr
        ⟨touch_iff.mpr ⟨⟨hA.2.1.trans hs',hA.1⟩,he⟩,mem_powerset.mpr
          (far_iff.mpr ⟨sdiff_subset.trans hs',rest_far hA⟩)⟩,union_sdiff_of_subset hA.2.1⟩
    · rintro ⟨A,B⟩ hq
      obtain ⟨ha,hb⟩ := mem_sigma.mp hq
      obtain ⟨hs,hf⟩ := far_iff.mp (mem_powerset.mp hb)
      exact (h.split _ (touch_iff.mp ha).1.1 _ hs hf).symm
  rw [← he,series,series,h₀,add_comm,sum_filter_add_sum_filter_not]

lemma activity (S : SetE) (e : Edge) :
    (∑ A ∈ touching S e, small^A.card * (2:ℝ)^(hood A).card) ≤ 1/2 := by
  have hh := rooted_sum (D := {e}) (r := 0) (c := 1/32768) (by norm_num) le_rfl
    (touching S e) (fun A ha => ⟨(touch_iff.mp ha).1.2.2 e (touch_iff.mp ha).2,by positivity⟩)
  rw [card_singleton,pow_one,mul_zero,Real.exp_zero,mul_one] at hh
  apply le_trans (b := (1/32:ℝ)*∑ A ∈ touching S e, (1/32768:ℝ)^A.card) _ (by linarith)
  rw [mul_sum]
  apply sum_le_sum
  intro A ha
  have hp := card_pos.mpr (touch_iff.mp ha).1.2.1
  have hn : 0 ≤ small := by unfold small; norm_num
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (hood_size A)) (pow_nonneg hn _)).trans
  rw [pow_mul,← mul_pow,show small * 2^12 = (1/32:ℝ)*(1/32768) by norm_num [small],mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (by norm_num) (by norm_num) hp.ne')
    (by positivity)

def stable (w : SetE → ℂ) (S : SetE) :=
  series w S ≠ 0 ∧ ∀ D ⊆ S, ‖series w D‖ ≤ 2^(S \ D).card * ‖series w S‖

lemma Good.stability (h : Good w S) : stable w S ∧
    ∀ e ∈ S, ‖series w S - series w (S.erase e)‖ ≤ ‖series w (S.erase e)‖ / 2 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have step (e) (he : e ∈ S) :
        ‖series w S - series w (S.erase e)‖ ≤ ‖series w (S.erase e)‖ / 2 := by
      have ht := (ih _ (erase_ssubset he) (h.mono (erase_subset _ _))).1
      rw [h.recur e,add_sub_cancel_left]
      apply (norm_sum_le _ _).trans
      apply le_trans _ ((mul_le_mul_of_nonneg_right (activity S e)
        (norm_nonneg (series w (S.erase e)))).trans_eq (show (1/2:ℝ)*_ = _/2 by ring))
      rw [sum_mul]
      apply sum_le_sum
      intro A ha
      have he' : e ∈ hood A := mem_biUnion.mpr ⟨e,(touch_iff.mp ha).2,self_neighbor _⟩
      have hs : S \ hood A ⊆ S.erase e := subset_erase.mpr
        ⟨sdiff_subset,fun hh => (mem_sdiff.mp hh).2 he'⟩
      have hu : S.erase e \ (S \ hood A) ⊆ hood A := by
        intro i hi
        exact by_contra fun hn => (mem_sdiff.mp hi).2 (mem_sdiff.mpr
          ⟨(mem_erase.mp (mem_sdiff.mp hi).1).2,hn⟩)
      rw [norm_mul,mul_assoc]
      exact mul_le_mul (h.bound A (touch_iff.mp ha).1.1) ((ht.2 _ hs).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card_le_card hu))
          (norm_nonneg _))) (norm_nonneg _) (by unfold small; positivity)
    have back (e) (he : e ∈ S) : ‖series w (S.erase e)‖ ≤ 2*‖series w S‖ := by
      linarith only [step e he,norm_sub_norm_le (series w (S.erase e)) (series w S),
        norm_sub_rev (series w S) (series w (S.erase e))]
    refine ⟨⟨?_,?_⟩,step⟩
    · rcases S.eq_empty_or_nonempty with rfl|⟨e,he⟩
      · simp [series,h.empty]
      have hp := (ih _ (erase_ssubset he) (h.mono (erase_subset _ _))).1.1
      exact norm_pos_iff.mp (by linarith [norm_pos_iff.mpr hp,back e he])
    intro D hd
    by_cases he : D = S
    · simp [he]
    obtain ⟨i,hi,hn⟩ := exists_of_ssubset (show D ⊂ S from
      ⟨hd,fun hh => he (Subset.antisymm hd hh)⟩)
    have he' : S \ D = insert i (S.erase i \ D) := by
      ext j; by_cases hj : j = i <;> simp [hj,hi,hn]
    apply ((ih _ (erase_ssubset hi) (h.mono (erase_subset _ _))).1.2 D
      (subset_erase.mpr ⟨hd,hn⟩)).trans
    rw [he',card_insert_of_notMem (by simp),pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (back i hi) (by positivity)

end Melting.Fine.Scalar.Gas

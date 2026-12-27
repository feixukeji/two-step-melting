import Melting.Tree

/-! Orient a spanning tree from any marked vertex. -/
noncomputable section
open Finset Function
namespace Melting.Tree
variable {I : Type} [LinearOrder I]

def edge (i j : I) := (min i j,max i j)

lemma edge_comm (i j : I) : edge i j = edge j i := by simp [edge,min_comm,max_comm]

inductive Grow (f : I → I) (r : I) : Finset I → Prop
  | start : Grow f r {r}
  | step {S : Finset I} (g : Grow f r S) {i : I} (hi : i ∉ S) (hp : f i ∈ S) :
      Grow f r (insert i S)

variable {f : I → I} {r : I} {S : Finset I}

lemma Grow.mem (h : Grow f r S) : r ∈ S := by
  induction h with
  | start => simp
  | step _ _ _ ih => exact mem_insert_of_mem ih

lemma Grow.closed (h : Grow f r S) : ∀ i ∈ S, i ≠ r → f i ∈ S := by
  induction h with
  | start => simp
  | @step S g j hj hp ih =>
    intro i hi hn
    rcases mem_insert.mp hi with rfl|h
    · exact mem_insert_of_mem hp
    · exact mem_insert_of_mem (ih i h hn)

lemma Grow.replace (h : Grow f r S) {g : I → I} (hg : ∀ i ∈ S, g i = f i) :
    Grow g r S := by
  induction h with
  | start => exact .start
  | @step S h i hi hp ih =>
    exact .step (ih (fun j hj => hg j (mem_insert_of_mem hj))) hi
      (by rwa [hg i (mem_insert_self _ _)])

def skeleton (r : I) (f : I → I) (S : Finset I) :=
  (S.erase r).image fun i => edge i (f i)

lemma Grow.constant (h : Grow f r S) (c : I → ℝ)
    (he : ∀ i ∈ S, i ≠ r → c i = c (f i)) :
    ∀ i ∈ S, c i = c r := by
  induction h with
  | start => simp
  | @step S g j hj hp ih =>
    have h₀ := ih (fun i hi => he i (mem_insert_of_mem hi))
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact (he i (mem_insert_self _ _) (fun h => hj (h.symm ▸ g.mem))).trans (h₀ _ hp)
    · exact h₀ i h

variable [Fintype I]

lemma skeleton_connected (h : Grow f r univ) :
    Connected Prod.fst Prod.snd (skeleton r f univ) := by
  intro c hc i j
  have ht := h.constant c (fun l hl hn => by
    have hw := hc (edge l (f l)) (mem_image.mpr ⟨l,mem_erase.mpr ⟨hn,hl⟩,rfl⟩)
    rcases le_total l (f l) with h|h
    · simpa [diff,edge,min_eq_left h,max_eq_right h,sub_eq_zero] using (sub_eq_zero.mp hw).symm
    · simpa [edge,min_eq_right h,max_eq_left h] using (sub_eq_zero.mp hw))
  exact (ht i (mem_univ _)).trans (ht j (mem_univ _)).symm

lemma no_extra {S D : Finset (I × I)} (hc : Connected Prod.fst Prod.snd S)
    (hs : S ⊆ D) (hf : Forest Prod.fst Prod.snd D) : S = D := by
  apply Subset.antisymm hs
  intro i hi
  by_contra hn
  obtain ⟨c,h⟩ := hf (fun j => if j = i then 1 else 0)
  have h₀ := hc c (fun j hj => (h j (hs hj)).trans
    (ite_eq_right (fun he : j = i => hn (he ▸ hj)))) i.2 i.1
  have h₁ := h i hi
  simp [diff,h₀] at h₁

lemma root_tree (D : Finset (I × I)) (r : I) (he : ∀ e ∈ D, e.1 < e.2)
    (ht : SpanningTree Prod.fst Prod.snd D) :
    ∃ f, Grow f r univ ∧ skeleton r f univ = D := by
  classical
  let Nice := fun S : Finset I => ∃ f, Grow f r S ∧ skeleton r f S ⊆ D
  let W := univ.filter Nice
  have hr : ({r} : Finset I) ∈ W :=
    mem_filter.mpr ⟨mem_univ _,id,.start,by simp [skeleton]⟩
  obtain ⟨S,hS,hm⟩ := exists_max_image W card ⟨_,hr⟩
  obtain ⟨f,hg,hf⟩ := (mem_filter.mp hS).2
  have closed (i j) (hi : i ∈ S) (hij : edge i j ∈ D) : j ∈ S := by
    by_contra hn
    let g := update f j i
    have h₀ := hg.replace (g := g) (fun k hk => update_of_ne
      (show k ≠ j from fun heq => hn (heq ▸ hk)) _ _)
    have h₁ : Grow g r (insert j S) := .step h₀ hn (by simpa [g])
    have h₂ : skeleton r g (insert j S) ⊆ D := by
      intro e he'
      obtain ⟨k,hk,rfl⟩ := mem_image.mp he'
      obtain ⟨hkr,hk⟩ := mem_erase.mp hk
      by_cases heq : k = j
      · subst k; simpa [g,edge_comm j i]
      · rw [show g k = f k from update_of_ne heq _ _]
        exact hf (mem_image.mpr ⟨k,mem_erase.mpr ⟨hkr,(mem_insert.mp hk).resolve_left heq⟩,rfl⟩)
    have h₃ := hm (insert j S) (mem_filter.mpr ⟨mem_univ _,g,h₁,h₂⟩)
    rw [card_insert_of_notMem hn] at h₃; omega
  let c := fun i => if i ∈ S then (1:ℝ) else 0
  have hc (e) (h : e ∈ D) : diff Prod.fst Prod.snd c e = 0 := by
    have ht : edge e.1 e.2 ∈ D := by
      simpa [edge,min_eq_left (he e h).le,max_eq_right (he e h).le] using h
    have hh : e.2 ∈ S ↔ e.1 ∈ S := ⟨fun h => closed _ _ h (by rwa [edge_comm e.2 e.1]),
      fun h => closed _ _ h ht⟩
    simp [c,diff,hh]
  have hU : S = univ := by
    apply eq_univ_of_forall
    intro i
    have hh := ht.1 c hc i r
    simpa [c,hg.mem] using hh
  subst S
  exact ⟨f,hg,no_extra (skeleton_connected hg) hf ht.2⟩

end Melting.Tree

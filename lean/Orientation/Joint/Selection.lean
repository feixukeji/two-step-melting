import Orientation.Joint.Separation

/-! Pick a sparse sequence of radii before the counting argument. -/
noncomputable section
open Finset
open scoped Classical
namespace Orientation.Joint

def innerR (t : ℕ) := 2^(12*t)
def outerR (k t : ℕ) := 2^(k+18*t+8)
def annulus (S : Finset Face) (k t : ℕ) (p : Face) :=
  ∀ f ∈ S, sep p f ≤ outerR k t → sep p f ≤ innerR t
def good (S : Finset Face) (k t : ℕ) :=
  (net S (k+18*t+10)).filter (annulus S k t)
def innerSet (S : Finset Face) (t : ℕ) (p : Face) :=
  S.filter (fun f => sep p f ≤ innerR t)

lemma radii (k t : ℕ) : 256 * innerR t ≤ outerR k t := by
  rw [outerR,pow_add,innerR]
  have hh : 2^(12*t) ≤ (2:ℕ)^(k+18*t) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

lemma net_far {S : Finset Face} {k t : ℕ} {x y : Face}
    (hx : x ∈ net S (k+18*t+10)) (hy : y ∈ net S (k+18*t+10)) (hn : x ≠ y) :
    4 * outerR k t < sep x y := by
  have h := net_spaced S (k+18*t+10) x hx y hy hn
  rw [show k+18*t+10 = k+18*t+8+2 by omega,pow_add] at h
  unfold outerR
  omega

theorem good_count (S : Finset Face) (k t : ℕ) :
    2 * number S (k+18*t+10) ≤ (good S k t).card + number S (12*t) := by
  let P := net S (k+18*t+10)
  let Q := P.filter (fun x => ¬annulus S k t x)
  have hs : Q ⊆ P := filter_subset _ _
  have hr := radii k t
  have hh (x : Face) (hx : x ∈ Q) :
      ∃ y ∈ S, sep x y ≤ outerR k t ∧ innerR t < sep x y := by
    have h := (mem_filter.mp hx).2
    unfold annulus at h
    push Not at h
    exact h
  choose! f hf hd he using hh
  have hx (x : Face) (hp : x ∈ P) (y : Face) (hq : y ∈ Q) :
      innerR t < sep x (f y) := by
    by_cases hn : x = y
    · subst x; exact he y hq
    have h := net_far hp (hs hq) hn
    have h' := sep_tri x (f y) y
    rw [sep_comm (f y) y] at h'
    have := hd y hq
    omega
  have hy (x : Face) (hp : x ∈ Q) (y : Face) (hq : y ∈ Q) (hn : x ≠ y) :
      innerR t < sep (f x) (f y) := by
    have h := net_far (hs hp) (hs hq) hn
    have h₁ := sep_tri x (f x) y
    have h₂ := sep_tri (f x) (f y) y
    rw [sep_comm (f y) y] at h₂
    have := hd x hp
    have := hd y hq
    omega
  have hin : Set.InjOn f Q := by
    intro x hp y hq heq
    by_contra hn
    have h := hy x hp y hq hn
    simp [heq] at h
  have hdis : Disjoint P (Q.image f) := by
    apply disjoint_left.mpr
    intro x hp hq
    obtain ⟨y,hm,rfl⟩ := mem_image.mp hq
    simpa using hx _ hp y hm
  have hsp : spaced (2^(12*t)) (P ∪ Q.image f) := by
    intro x h₁ y h₂ hn
    rcases mem_union.mp h₁ with h₁|h₁ <;> rcases mem_union.mp h₂ with h₂|h₂
    · have := net_far h₁ h₂ hn
      change innerR t < _
      omega
    · obtain ⟨y',hh',rfl⟩ := mem_image.mp h₂
      exact hx _ h₁ _ hh'
    · obtain ⟨x',hh',rfl⟩ := mem_image.mp h₁
      rw [sep_comm]
      exact hx _ h₂ _ hh'
    · obtain ⟨x',h₁',rfl⟩ := mem_image.mp h₁
      obtain ⟨y',h₂',rfl⟩ := mem_image.mp h₂
      exact hy _ h₁' _ h₂' (fun h => hn (congrArg f h))
  have hu := le_number (union_subset (net_subset _ _)
    (image_subset_iff.mpr hf)) hsp
  rw [card_union_of_disjoint hdis,card_image_of_injOn hin] at hu
  have H : (good S k t).card + Q.card = P.card := card_filter_add_card_filter_not _
  change 2 * P.card ≤ _
  omega

lemma inner_level (S : Finset Face) (p : Face) (t : ℕ) :
    level (innerSet S t p) ≤ 12*t+1 := by
  apply level_le.mpr
  intro f hf g hg
  have h := sep_tri f p g
  rw [sep_comm f p] at h
  rw [pow_succ]
  have h₁ : sep p f ≤ 2^(12*t) := (mem_filter.mp hf).2
  have h₂ : sep p g ≤ 2^(12*t) := (mem_filter.mp hg).2
  omega

theorem selected_charge {b : Block} {k t : ℕ} (hi : isolated k b)
    (ht : 12*t+10 ≤ level b.S) {p : Face} (hp : p ∈ good b.S k t) :
    ∑ f ∈ innerSet b.S t p, b.q f ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
  let E := innerSet b.S t p
  have hn : E.Nonempty := ⟨p,mem_filter.mpr ⟨net_subset _ _ h₁,by simp⟩⟩
  have he : level E ≤ 12*t+1 := inner_level _ _ _
  have hne : E ≠ b.S := fun h => by rw [h] at he; omega
  intro hz
  obtain ⟨x,hx,y,hy,hxy⟩ := hi E hn (filter_subset _ _) hne hz
  have hu : stop k E ≤ k+18*t+1 := by unfold stop; omega
  have hr : 2 * 2^(k+18*t+1) ≤ outerR k t := by
    rw [outerR,show k+18*t+8 = k+18*t+1+7 by omega,pow_add 2 (k+18*t+1) 7]
    omega
  have hx' : sep p x ≤ innerR t := (mem_filter.mp hx).2
  have ht' : sep p y ≤ outerR k t := by
    have := hxy.trans (Nat.pow_le_pow_right (by decide) hu)
    have := radii k t
    have := sep_tri p x y
    omega
  exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,h₂ y (mem_sdiff.mp hy).1 ht'⟩)

end Orientation.Joint

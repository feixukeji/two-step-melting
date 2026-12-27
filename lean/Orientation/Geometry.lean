import Orientation.Statement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

noncomputable section
open Real
namespace Orientation

@[simp] lemma lat_zero : lat 0 = 0 := by simp [lat, cart]
@[simp] lemma lat_sub (x y : T) : lat (x-y) = lat x - lat y := by
  ext <;> simp [lat, cart] <;> ring
@[simp] lemma lat_add (x y : T) : lat (x+y) = lat x + lat y := by
  ext <;> simp [lat, cart] <;> ring
@[simp] lemma dir₀ (x : T) : dir (x,0) = (1,0) := by
  simp [dir, head, tail, a, lat, cart]
@[simp] lemma dir₁ (x : T) : dir (x,1) = (1/2,√3/2) := by
  simp [dir, head, tail, b, lat, cart]
@[simp] lemma dir₂ (x : T) : dir (x,2) = (-1/2,√3/2) := by
  norm_num [dir, head, tail, a, b, lat, cart]

lemma sq_nonneg' (v : V) : 0 ≤ sq v := by
  unfold sq dot
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
@[simp] lemma sq_zero : sq 0 = 0 := by simp [sq, dot]
lemma sq_eq_zero {v : V} : sq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    unfold sq dot at h
    ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  · rintro rfl
    exact sq_zero
lemma dir_unit (e : Edge) : sq (J (dir e)) = 1 := by
  obtain ⟨x,j⟩ := e
  fin_cases j <;> norm_num [sq, J, dot] <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

@[simp] lemma curl_d (v : T → V) (f : Face) : curl (d v) f = 0 := by
  obtain ⟨x,c⟩ := f
  cases c <;> simp [curl,d,head,tail,add_right_comm x a b]

theorem curl_B (s : State) (f : Face) : curl (B s) f = -lat (q s f) := by
  have h := curl_d (u s) f
  obtain ⟨x,c⟩ := f
  cases c <;> simp [curl, B, q] at h ⊢ <;> rw [← sub_zero (_ - _ : V), ← h] <;> abel

lemma edge_mem_iff (Λ : Region) (e : Edge) :
    e ∈ edges Λ ↔ tail e ∈ Λ ∨ head e ∈ Λ := by
  obtain ⟨x,j⟩ := e
  fin_cases j <;> simp [edges, starEdges, head, tail, eq_sub_iff_add_eq, -Prod.exists, and_or_left, exists_or, or_comm]

lemma face_up (Λ : Region) (x : T) :
    (x,true) ∈ faces Λ ↔ x ∈ Λ ∨ x+a ∈ Λ ∨ x+b ∈ Λ := by
  simp [faces, starFaces, eq_sub_iff_add_eq, -Prod.exists, and_or_left, exists_or, or_comm]
lemma face_down (Λ : Region) (x : T) :
    (x,false) ∈ faces Λ ↔ x+b+a ∈ Λ ∨ x+b ∈ Λ ∨ x+a ∈ Λ := by
  simp [faces, starFaces, eq_sub_iff_add_eq, -Prod.exists, and_or_left, exists_or, or_comm, or_assoc]

lemma inactive_curl {Λ : Region} {M : Type} [AddCommGroup M]
    (X : Edge → M) (hX : ∀ e, e ∉ edges Λ → X e = 0) (f : Face)
    (hf : f ∉ faces Λ) : curl X f = 0 := by
  obtain ⟨x,c⟩ := f
  cases c
  · simp only [face_down, not_or] at hf
    simp [curl, hX _ (show (x+a,1) ∉ edges Λ by
      simp [edge_mem_iff, head, tail, add_right_comm x a b, hf]),
      hX _ (show (x+b,0) ∉ edges Λ by simp [edge_mem_iff, head, tail, hf]),
      hX _ (show (x,2) ∉ edges Λ by simp [edge_mem_iff, head, tail, hf])]
  · simp only [face_up, not_or] at hf
    simp [curl, hX _ (show (x,0) ∉ edges Λ by simp [edge_mem_iff, head, tail, hf]),
      hX _ (show (x,1) ∉ edges Λ by simp [edge_mem_iff, head, tail, hf]),
      hX _ (show (x,2) ∉ edges Λ by simp [edge_mem_iff, head, tail, hf])]

lemma inactive_B {Λ : Region} (p : Sample Λ) (e : Edge) (he : e ∉ edges Λ) :
    B (fill Λ 0 p) e = 0 := by
  have hh := he
  rw [edge_mem_iff, not_or] at hh
  simp [B, d, u, fill, he, hh]

private lemma flat (r s t : V) (hc : r + t = s)
    (hr : dot (1,0) r = 0) (hs : dot (1/2,√3/2) s = 0)
    (ht : dot (-1/2,√3/2) t = 0) :
    (r = 0 → s = 0 ∧ t = 0) ∧ (t = 0 → r = 0) := by
  have hp : (√3 : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    rw [h,zero_add] at hc
    subst s
    simp only [dot] at hs ht
    have h₁ : t.1 = 0 := by linarith
    have h₂ : √3 * t.2 = 0 := by linarith
    have ht' : t = 0 := Prod.ext h₁ ((mul_eq_zero.mp h₂).resolve_left hp)
    exact ⟨ht', ht'⟩
  · intro h
    rw [h,add_zero] at hc
    subst s
    simp [dot] at hr hs
    have h₂ : √3 * r.2 = 0 := by linarith
    exact Prod.ext hr ((mul_eq_zero.mp h₂).resolve_left hp)

/-- Finite-support rigidity, without any connectedness requirement.
A nonzero horizontal edge would propagate forever in the b direction. -/
theorem rigid (D : Finset Edge) (X : Edge → V) (hD : ∀ e, e ∉ D → X e = 0)
    (hP : ∀ e, P X e = 0) (hC : ∀ f, curl X f = 0) : X = 0 := by
  simp only [P] at hP
  have up (x : T) := flat (X (x,0)) (X (x,1)) (X (x,2))
    (sub_eq_zero.mp (hC (x,true))) (by simpa using hP (x,0))
    (by simpa using hP (x,1)) (by simpa using hP (x,2))
  have down (x : T) := flat (X (x+b,0)) (X (x+a,1)) (X (x,2))
    (by have h := hC (x,false)
        simp only [curl, Bool.false_eq_true, ↓reduceIte, sub_sub, sub_eq_zero] at h
        exact h.symm) (by simpa using hP (x+b,0))
    (by simpa using hP (x+a,1)) (by simpa using hP (x,2))
  have hz : ∀ x : T, X (x,0) = 0 := by
    let S := (D.image Prod.fst).filter (fun x => X (x,0) ≠ 0)
    have mem (x : T) (h : X (x,0) ≠ 0) : x ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(x,0),
        by_contra fun hn => h (hD _ hn), rfl⟩,h⟩
    intro z
    by_contra hn
    obtain ⟨x,hx,hm⟩ := Finset.exists_max_image S Prod.snd ⟨z,mem z hn⟩
    have hnext : X (x+b,0) ≠ 0 := fun h =>
      (Finset.mem_filter.mp hx).2 ((up x).2 ((down x).1 h).2)
    have h := hm _ (mem _ hnext)
    simp [b] at h
  funext e
  obtain ⟨x,j⟩ := e
  fin_cases j
  · exact hz x
  · exact ((up x).1 (hz x)).1
  · exact ((up x).1 (hz x)).2

end Orientation

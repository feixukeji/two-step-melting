import Melting.Fine.Lower.Mode
import Melting.Fine.Lower.Transform
import Orientation.Geometry

/-! Transform of the three oriented bonds and the two oriented faces
at each base point. Padding by zero accounts for all boundary terms. -/
noncomputable section
open Orientation Orientation.Infinite Real Finset MeasureTheory
namespace Melting.Fine.Lower

def sites (Λ : Region) :=
  (edges Λ).image Prod.fst ∪ (faces Λ).image Prod.fst ∪
    ((edges Λ).image (fun e => e.1-a) ∪ (edges Λ).image (fun e => e.1-b))

variable {Λ : Region} {X : Edge → V}

lemma mem_sites {e : Edge} (he : e ∈ edges Λ) : e.1 ∈ sites Λ :=
  mem_union_left _ (mem_union_left _ (mem_image_of_mem _ he))

lemma mem_sites_face {f : Face} (hf : f ∈ faces Λ) : f.1 ∈ sites Λ :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hf))

def Supported (Λ : Region) (X : Edge → V) := ∀ e ∉ edges Λ, X e = 0

def normal (X : Edge → V) (i : Fin 3) (x : T) := P X (x,i)
def tangent (X : Edge → V) (i : Fin 3) (x : T) := dot (J (dir (x,i))) (X (x,i))
def row (X : Edge → V) (i : Fin 3) (l : V → ℝ) (x : T) := l (X (x,i))
def face (X : Edge → V) (j : Bool) (l : V → ℝ) (x : T) := l (curl X (x,j))

lemma Supported.at_site (h : Supported Λ X) {x : T} (hx : x ∉ sites Λ) (i : Fin 3) :
    X (x,i) = 0 := h _ fun he => hx (mem_sites he)
lemma Supported.normal (h : Supported Λ X) (i : Fin 3) : covers (sites Λ) (normal X i) :=
  fun _ hx => by simp [Lower.normal,P,dot,h.at_site hx]
lemma Supported.tangent (h : Supported Λ X) (i : Fin 3) : covers (sites Λ) (tangent X i) :=
  fun _ hx => by simp [Lower.tangent,dot,h.at_site hx]
lemma Supported.face (h : Supported Λ X) (j : Bool) {l : V → ℝ} (hl : l 0 = 0) :
    covers (sites Λ) (face X j l) :=
  fun _ hx => by rw [Lower.face,inactive_curl X h _ (fun hh => hx (mem_sites_face hh)),hl]

def freq (Λ : Region) (X : Edge → V) (k : V) : Mode :=
  ⟨hat (sites Λ) (row X 0 Prod.fst) k,hat (sites Λ) (row X 0 Prod.snd) k,
   hat (sites Λ) (row X 1 Prod.fst) k,hat (sites Λ) (row X 1 Prod.snd) k,
   hat (sites Λ) (row X 2 Prod.fst) k,hat (sites Λ) (row X 2 Prod.snd) k⟩

lemma p_hat (Λ : Region) (X : Edge → V) (k : V) :
    (freq Λ X k).p = hat (sites Λ) (normal X 0) k := by
  simp [Mode.p,freq,hat,normal,P,dir₀,dot,row]

lemma q_hat (Λ : Region) (X : Edge → V) (k : V) :
    (freq Λ X k).q = hat (sites Λ) (normal X 1) k := by
  simp only [Mode.q,freq,hat,Finset.sum_div,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by simp [normal,P,dot,row,area]; ring

lemma s_hat (Λ : Region) (X : Edge → V) (k : V) :
    (freq Λ X k).s = hat (sites Λ) (normal X 2) k := by
  simp only [Mode.s,freq,hat,← sum_neg_distrib,Finset.sum_div,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by simp [normal,P,dot,row,area]; ring

lemma tangent_hat (Λ : Region) (X : Edge → V) (k : V) (i : Fin 3) :
    (freq Λ X k).transverse i = hat (sites Λ) (tangent X i) k := by
  fin_cases i
  · simp [Mode.transverse,Mode.u,freq,hat,tangent,J,dot,row]
  · change (freq Λ X k).v = hat (sites Λ) (tangent X 1) k
    simp only [Mode.v,freq,hat,Finset.sum_div,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun x _ => by simp [tangent,J,dot,row,area]; ring
  · change (freq Λ X k).r = hat (sites Λ) (tangent X 2) k
    simp only [Mode.r,freq,hat,Finset.sum_div,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by simp [tangent,J,dot,row,area]; ring

lemma up_hat (Λ : Region) (X : Edge → V) (k : V) :
    (freq Λ X k).up₁ = hat (sites Λ) (face X true Prod.fst) k ∧
    (freq Λ X k).up₂ = hat (sites Λ) (face X true Prod.snd) k := by
  simp only [Mode.up₁,Mode.up₂,freq,hat,← sum_add_distrib,← sum_sub_distrib]
  constructor <;> apply sum_congr rfl <;> intro x _ <;> simp [face,row,curl,mul_add,mul_sub]

lemma shift_a (h : Supported Λ X) (k : V) {l : V → ℝ} (hl : l 0 = 0) :
    hat (sites Λ) (fun x => row X 1 l (x+a)) k =
      phase (-k.1) * hat (sites Λ) (row X 1 l) k := by
  have hd : dot k ((a.1:ℝ),a.2) = k.1 := by simp [dot,a]
  rw [hat_shift (S := sites Λ) (f := row X 1 l) k a,hd]
  · exact fun x hx => by rw [row,h.at_site hx,hl]
  · intro x hx
    have he : (x+a,1) ∉ edges Λ := fun he => hx (mem_union_right _ (mem_union_left _
      (mem_image.mpr ⟨(x+a,1),he,add_sub_cancel_right _ _⟩)))
    simp only [row,h _ he,hl]

lemma shift_b (h : Supported Λ X) (k : V) {l : V → ℝ} (hl : l 0 = 0) :
    hat (sites Λ) (fun x => row X 0 l (x+b)) k =
      phase (-k.2) * hat (sites Λ) (row X 0 l) k := by
  have hd : dot k ((b.1:ℝ),b.2) = k.2 := by simp [dot,b]
  rw [hat_shift (S := sites Λ) (f := row X 0 l) k b,hd]
  · exact fun x hx => by rw [row,h.at_site hx,hl]
  · intro x hx
    have he : (x+b,0) ∉ edges Λ := fun he => hx (mem_union_right _ (mem_union_right _
      (mem_image.mpr ⟨(x+b,0),he,add_sub_cancel_right _ _⟩)))
    simp only [row,h _ he,hl]

lemma down_hat (h : Supported Λ X) (k : V) :
    (freq Λ X k).down₁ k = hat (sites Λ) (face X false Prod.fst) k ∧
    (freq Λ X k).down₂ k = hat (sites Λ) (face X false Prod.snd) k := by
  simp only [Mode.down₁,Mode.down₂,freq,
    ← shift_a h k (l := Prod.fst) rfl,← shift_a h k (l := Prod.snd) rfl,
    ← shift_b h k (l := Prod.fst) rfl,← shift_b h k (l := Prod.snd) rfl]
  simp only [hat,← sum_sub_distrib]
  constructor <;> apply sum_congr rfl <;> intro x _ <;> simp [face,row,curl,mul_sub]

end Melting.Fine.Lower

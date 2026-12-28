import Melting.Fine.Packing
import Melting.Fine.Free

/-! Leave one empty row and column between adjacent copies. All bond
and face labels of a box of side `m+1` lie in a square of side `m+2`. -/
noncomputable section
open Orientation Real Finset
open Melting.Upper.Block
namespace Melting.Fine

lemma box_mem (x y : T) (n : ℕ) :
    y ∈ box x n ↔ x.1 ≤ y.1 ∧ y.1 ≤ x.1+n ∧ x.2 ≤ y.2 ∧ y.2 ≤ x.2+n := by
  simp [box,and_assoc]

lemma box_valid (x : T) (n : ℕ) : IsBox (box x n) :=
  ⟨⟨x,by simp [box_mem]⟩,x.1,x.1+n,x.2,x.2+n,fun i j => box_mem x (i,j) n⟩

lemma box_size (x : T) (n : ℕ) : (box x n).card = (n+1)^2 := by
  rw [box,card_product,Int.card_Icc,Int.card_Icc,pow_two]
  congr 1 <;> omega

def band (x y : T) (m : ℕ) :=
  x.1-1 ≤ y.1 ∧ y.1 ≤ x.1+m ∧ x.2-1 ≤ y.2 ∧ y.2 ≤ x.2+m

variable {x y : T} {m n : ℕ}

lemma face_band (f : Face) (h : f ∈ faces (box x m)) : band x f.1 m := by
  obtain ⟨z,c⟩ := f
  cases c <;> simp [face_down,face_up,band,box_mem,a,b] at * <;> omega

lemma edge_band (e : Edge) (h : e ∈ edges (box x m)) : band x e.1 m := by
  obtain ⟨z,c⟩ := e
  fin_cases c <;> simp [edge_mem_iff,tail,head,band,box_mem,a,b] at * <;> omega

lemma faces_le (x : T) (n : ℕ) : (faces (box x n)).card ≤ (n+2)^2 * 2 := by
  have hs : faces (box x n) ⊆ box (x-(1,1)) (n+1) ×ˢ (univ : Finset Bool) := by
    intro f hf
    have hh := face_band _ hf
    simp [band,box_mem] at *
    omega
  simpa [card_product,box_size] using card_le_card hs

def tiles (n m : ℕ) := range (n/(m+2)) ×ˢ range (n/(m+2))
def offset (x y : T) (m : ℕ) (i : ℕ × ℕ) : T :=
  (x.1-y.1 + (m+2:ℤ)*i.1,x.2-y.2 + (m+2:ℤ)*i.2)

private lemma fit {i : ℕ} (hi : i < n/(m+2)) :
    (m+2:ℤ)*i + m ≤ n := by
  have h := (Nat.mul_le_mul_left (m+2) (show i+1 ≤ n/(m+2) from hi)).trans
    (Nat.mul_div_le n _)
  rw [Nat.mul_add,Nat.mul_one] at h
  exact_mod_cast (show (m+2)*i+m ≤ n by omega)

private lemma unique_index (m : ℕ) (i j : ℕ) (z : ℤ)
    (hi : -1 ≤ z-(m+2:ℤ)*i ∧ z-(m+2:ℤ)*i ≤ m)
    (hj : -1 ≤ z-(m+2:ℤ)*j ∧ z-(m+2:ℤ)*j ≤ m) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have hh := mul_le_mul_of_nonneg_left
      (show (i:ℤ)+1 ≤ j by omega) (by positivity : (0:ℤ) ≤ m+2)
    rw [mul_add,mul_one] at hh; omega
  · exact h
  · have hh := mul_le_mul_of_nonneg_left
      (show (j:ℤ)+1 ≤ i by omega) (by positivity : (0:ℤ) ≤ m+2)
    rw [mul_add,mul_one] at hh; omega

private lemma separate (i j : ℕ × ℕ) (z : T)
    (hi : band y (z-offset x y m i) m) (hj : band y (z-offset x y m j) m) : i = j := by
  simp only [band,offset,Prod.fst_sub,Prod.snd_sub] at hi hj
  exact Prod.ext (unique_index m _ _ (z.1-x.1) (by omega) (by omega))
    (unique_index m _ _ (z.2-x.2) (by omega) (by omega))

theorem tile_packing (x y : T) (n m : ℕ) :
    Packing (box x n) (box y m) (tiles n m) (offset x y m) := by
  have h (i) (hi : i ∈ tiles n m) (z : T) (hz : z ∈ box y m) :
      z + offset x y m i ∈ box x n := by
    simp only [tiles,mem_product,mem_range] at hi
    have hu := fit hi.1
    have hv := fit hi.2
    have h₁ : 0 ≤ (m+2:ℤ)*i.1 := by positivity
    have h₂ : 0 ≤ (m+2:ℤ)*i.2 := by positivity
    simp only [box_mem,offset,Prod.fst_add,Prod.snd_add] at *
    omega
  constructor
  · intro i hi e he
    let v := offset x y m i
    have ht : tail (front v e) = tail e + v := by
      have hh := back_tail v (front v e)
      rw [back_front] at hh
      exact (eq_sub_iff_add_eq.mp hh).symm
    have hh : head (front v e) = head e + v := by
      have hh := back_head v (front v e)
      rw [back_front] at hh
      exact (eq_sub_iff_add_eq.mp hh).symm
    rw [edge_mem_iff,ht,hh]
    exact ((edge_mem_iff _ _).mp he).imp (h i hi _) (h i hi _)
  · rintro i hi ⟨z,c⟩ hf
    have h₁ := h i hi
    cases c
    · rw [face_down] at hf
      simp only [face_down,add_right_comm _ (offset x y m i)]
      exact hf.imp (h₁ _) (Or.imp (h₁ _) (h₁ _))
    · rw [face_up] at hf
      simp only [face_up,add_right_comm _ (offset x y m i)]
      exact hf.imp (h₁ _) (Or.imp (h₁ _) (h₁ _))
  · exact fun i _ j _ e hi hj => separate (x := x) i j e.1 (edge_band _ hi) (edge_band _ hj)
  · exact fun i _ j _ f hi hj => separate (x := x) i j f.1 (face_band _ hi) (face_band _ hj)

theorem tile_bound {w β : ℝ} (hw : 0 < w) (hb : 0 < β) (k : V) (ξ : Pol)
    (x y : T) (n m : ℕ) :
    (↑(n/(m+2) : ℕ) : ℝ)^2 * power w β k ξ (box y m) ≤ power w β k ξ (box x n) := by
  simpa [tiles,pow_two] using packing_bound (box_valid _ _) (tile_packing x y n m) hw hb k ξ

end Melting.Fine

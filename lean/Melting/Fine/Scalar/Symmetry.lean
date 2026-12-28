import Melting.Fine.Scalar.Embed

/-! Rotated boxes can be packed at asymptotically full density. This
gives an exact symmetry of the infinite-volume scalar coefficient at
every temperature, without assuming continuity in the frequency. -/
noncomputable section
open Orientation Real Finset Filter
open Melting.Upper.Block
open scoped Topology
namespace Melting.Fine.Scalar

def side (l m : ℕ) := l*(m+2)+2*m+2
def grid (l : ℕ) := range l ×ˢ range l
def shift (y : T) (m : ℕ) (i : ℕ × ℕ) : T :=
  ((m+2:ℤ)*i.1-y.1,-((m+2:ℤ)*(i.1+i.2+2))-y.2)

private lemma spacing (m : ℕ) (i j : ℤ) (z : ℤ)
    (hi : -1 ≤ z-(m+2:ℤ)*i ∧ z-(m+2:ℤ)*i ≤ m)
    (hj : -1 ≤ z-(m+2:ℤ)*j ∧ z-(m+2:ℤ)*j ≤ m) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have hh := mul_le_mul_of_nonneg_left (show i+1 ≤ j by omega) (by positivity : (0:ℤ) ≤ m+2)
    rw [mul_add,mul_one] at hh; omega
  · exact h
  · have hh := mul_le_mul_of_nonneg_left (show j+1 ≤ i by omega) (by positivity : (0:ℤ) ≤ m+2)
    rw [mul_add,mul_one] at hh; omega

private lemma separate {y : T} {m : ℕ} (i j : ℕ × ℕ) (z : T)
    (hi : band y (z-shift y m i) m) (hj : band y (z-shift y m j) m) : i = j := by
  simp only [band,shift,Prod.fst_sub,Prod.snd_sub] at hi hj
  have h₁ := spacing m i.1 j.1 z.1 (by omega) (by omega)
  have h₂ := spacing m (-((i.1:ℤ)+i.2+2)) (-((j.1:ℤ)+j.2+2)) z.2
    (by rw [mul_neg]; omega) (by rw [mul_neg]; omega)
  exact Prod.ext (by omega) (by omega)

private lemma fit {l : ℕ} {i : ℕ × ℕ} (hi : i ∈ grid l) (y : T) (m : ℕ)
    (z : T) (hz : z ∈ box y m) :
    z + shift y m i ∈ (box 0 (side l m)).image turn.symm := by
  simp only [grid,mem_product,mem_range] at hi
  have aux (j : ℕ) (hj : j < l) : 0 ≤ (m+2:ℤ)*j ∧ (m+2:ℤ)*j + (m+2) ≤ (l:ℤ)*(m+2) :=
    ⟨by positivity,by rw [← mul_add_one,mul_comm (l:ℤ)]
                      exact mul_le_mul_of_nonneg_left (by omega) (by positivity)⟩
  obtain ⟨h₁,h₂⟩ := aux i.1 hi.1
  obtain ⟨h₃,h₄⟩ := aux i.2 hi.2
  rw [mem_back]
  simp only [box_mem,turn,Equiv.coe_fn_mk,Prod.fst_add,Prod.snd_add,shift,side,Prod.fst_zero,
    Prod.snd_zero,zero_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hz ⊢
  rw [mul_add,mul_add]
  omega

theorem packing (y : T) (l m : ℕ) :
    Packing ((box 0 (side l m)).image turn.symm) (box y m) (grid l) (shift y m) := by
  constructor
  · intro i hi e he
    let v := shift y m i
    have ht : tail (front v e) = tail e + v := by
      have hh := back_tail v (front v e)
      rw [back_front] at hh
      exact (eq_sub_iff_add_eq.mp hh).symm
    have hh : head (front v e) = head e + v := by
      have h := back_head v (front v e)
      rw [back_front] at h
      exact (eq_sub_iff_add_eq.mp h).symm
    rw [edge_mem_iff,ht,hh]
    exact ((edge_mem_iff _ _).mp he).imp (fit hi _ _ _) (fit hi _ _ _)
  · rintro i hi ⟨z,c⟩ hf
    have hh := fit hi y m
    cases c
    · rw [face_down] at hf
      simp only [face_down,add_right_comm _ (shift y m i)]
      exact hf.imp (hh _) (Or.imp (hh _) (hh _))
    · rw [face_up] at hf
      simp only [face_up,add_right_comm _ (shift y m i)]
      exact hf.imp (hh _) (Or.imp (hh _) (hh _))
  · exact fun i _ j _ e hi hj => separate i j e.1 (edge_band _ hi) (edge_band _ hj)
  · exact fun i _ j _ f hi hj => separate i j f.1 (face_band _ hi) (face_band _ hj)

lemma enclose (n : ℕ) : (box 0 n).image turn.symm ⊆ box (0,-2*(n:ℤ)) (3*n) := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  simp [turn,box_mem] at hy ⊢
  omega

variable {w β : ℝ}

lemma intensity_le (hw : 0 < w) (hb : 0 < β) (k e : V) :
    intensity w β k (realPol e) ≤ intensity w β (R k) (realPol (R e)) := by
  apply csSup_le (show (rates w β k (realPol e)).Nonempty from ⟨_,0,0,rfl⟩)
  rintro _ ⟨y,m,rfl⟩
  have ht := ((tendsto_natCast_div_add_atTop (2:ℝ)).pow 2).mul_const
    (power w β k (realPol e) (box y m) / (m+2:ℝ)^2)
  rw [one_pow,one_mul] at ht
  apply le_of_tendsto ht
  filter_upwards with l
  have hh := rotated_packing (box_valid _ _) (box_valid _ _) (enclose _)
    (packing y l m) hw hb k e
  have hs : (side l m:ℝ)+2 = ((l:ℝ)+2)*(m+2) := by unfold side; push_cast; ring
  have hc : ((grid l).card:ℝ) = (l:ℝ)^2 := by simp [grid,pow_two]
  apply le_trans _ (le_intensity hw hb _ _ 0 (side l m))
  apply le_trans _ (div_le_div_of_nonneg_right hh (sq_nonneg _))
  rw [hs,hc,div_pow,mul_pow,div_mul_div_comm]

theorem intensity_R (hw : 0 < w) (hb : 0 < β) (k e : V) :
    intensity w β (R k) (realPol (R e)) = intensity w β k (realPol e) := by
  refine le_antisymm ((intensity_le hw hb _ _).trans ?_) (intensity_le hw hb k e)
  simpa only [R_period] using intensity_le hw hb (R (R k)) (R (R e))

theorem coefficient_R (hw : 0 < w) (hb : 0 < β) (k : V) :
    coefficient w β (R k) = coefficient w β k := by
  rw [coefficient,direction_R,intensity_R hw hb,coefficient]

end Melting.Fine.Scalar

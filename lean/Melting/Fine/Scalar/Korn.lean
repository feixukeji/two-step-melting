import Melting.Fine.Scalar.Cells
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Recover transverse differences from the energy on a finite
neighborhood, with a bound linear in the separation. -/
noncomputable section
open Orientation Real Finset
open Melting.Upper (grid_le grid_self grid_triangle grid_symm square mem_square)
namespace Melting.Fine.Scalar
local notation "grid" => Melting.Upper.grid

def costScale (w β : ℝ) := (√β)⁻¹ + (√(2*β*w))⁻¹
lemma costScale_nn (w β : ℝ) : 0 ≤ costScale w β := by unfold costScale; positivity
def twist (X : Edge → V) (e : Edge) := dot (J (dir e)) (X e)

variable {w β C : ℝ} {n : ℕ} {X : Edge → V}

def LocalBound (w β : ℝ) (X : Edge → V) (n : ℕ) (C : ℝ) :=
  ∀ x, grid 0 x ≤ n + 4 → ∀ i, |out w β X x i| ≤ C

namespace LocalBound
variable (h : LocalBound w β X n C) (hw : 0 < w) (hb : 0 < β)
include h
lemma nn : 0 ≤ C := (abs_nonneg _).trans (h 0 (by simp) (.inl 0))

include hb in
lemma longitudinal {x : T} (hx : grid 0 x ≤ n+4) (i : Fin 3) :
    |P X (x,i)| ≤ costScale w β*C := by
  have hh := h x hx (.inl i)
  change |√β * P X (x,i)| ≤ C at hh
  rw [abs_mul,abs_of_pos (by positivity : 0 < √β)] at hh
  apply le_trans (b := (√β)⁻¹*C) ((le_inv_mul_iff₀ (by positivity)).mpr hh)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) h.nn

include hw hb
lemma charge {x : T} (hx : grid 0 x ≤ n+4) (j : Bool) (i : Axis) :
    |coord (curl X (x,j)) i| ≤ costScale w β*C := by
  have hh := h x hx (.inr (j,i))
  change |√(2*β*w)*coord (curl X (x,j)) i| ≤ C at hh
  rw [abs_mul,abs_of_pos (by positivity : 0 < √(2*β*w))] at hh
  apply le_trans (b := (√(2*β*w))⁻¹*C) ((le_inv_mul_iff₀ (by positivity)).mpr hh)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) h.nn

lemma face_est {f : Face} (hf : grid 0 f.1 ≤ n+3) :
    faceCost X 0 f ≤ 5*(costScale w β*C)^2 := by
  obtain ⟨x,j⟩ := f
  have hx : grid 0 x ≤ n+3 := hf
  have ha : grid 0 (x+a) ≤ n+4 := by
    apply (grid_triangle 0 x _).trans
    have : grid x (x+a) ≤ 1 := by simp [grid_le,a]
    omega
  have hb' : grid 0 (x+b) ≤ n+4 := by
    apply (grid_triangle 0 x _).trans
    have : grid x (x+b) ≤ 1 := by simp [grid_le,b]
    omega
  have ht {y} (hy : grid 0 y ≤ n+4) (i) : P X (y,i)^2 ≤ (costScale w β*C)^2 :=
    sq_le_sq.mpr ((h.longitudinal hb hy i).trans (le_abs_self _))
  have hv (i) := sq_le_sq.mpr ((h.charge hw hb (show grid 0 x ≤ n+4 by omega) j i).trans
    (le_abs_self _))
  have hh : Orientation.sq (localQ X 0 (x,j)) ≤ 2*(costScale w β*C)^2 := by
    have he : curl (0 : Edge → ℝ) (x,j) = 0 := by simp [curl]
    have hq : localQ X 0 (x,j) = -curl X (x,j) := by simp [localQ,he]
    simpa [hq,Orientation.sq,dot,coord,pow_two,two_mul] using add_le_add (hv 0) (hv 1)
  have ht' := ht (y := x) (by omega)
  cases j
  · simp only [faceCost,incidence,Bool.false_eq_true,↓reduceIte,sub_neg_eq_add]
    rw [show curl (0 : Edge → ℝ) (x,false) = 0 by simp [curl]]
    linarith only [hh,ht ha 1,ht hb' 0,ht' 2]
  · simp only [faceCost,incidence,↓reduceIte,sub_neg_eq_add]
    rw [show curl (0 : Edge → ℝ) (x,true) = 0 by simp [curl]]
    linarith only [hh,ht' 0,ht' 2,ht' 1]

lemma star_est {x : T} (hx : grid 0 x ≤ n+1) :
    starCost X 0 x ≤ 30*(costScale w β*C)^2 := by
  have ht (f) (hf : f ∈ starFaces x) : grid 0 f.1 ≤ n+3 := by
    apply (grid_triangle 0 x _).trans
    have : grid x f.1 ≤ 2 := by
      simp only [starFaces,mem_insert,mem_singleton] at hf
      rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [grid_le,a,b]
    omega
  apply (sum_le_sum fun f hf => h.face_est hw hb (ht f hf)).trans
  rw [sum_const,nsmul_eq_mul]
  have hc : ((starFaces x).card:ℝ) ≤ 6 := by
    exact_mod_cast (card_stars x).2
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 5*(costScale w β*C)^2)).trans_eq
    (by ring)

lemma near {x : T} (hx : grid 0 x ≤ n+1) {e : Edge} (he : e ∈ starEdges x) :
    |twist X e - angle X 0 x| ≤ 300*(costScale w β*C) := by
  have hh := (endpoint_bound X 0 x e he).trans
    (mul_le_mul_of_nonneg_left (h.star_est hw hb hx) (by norm_num))
  have h₀ : endpoint X 0 e x = twist X e := by simp [endpoint,twist]
  rw [h₀] at hh
  have ht := mul_nonneg (costScale_nn w β) h.nn
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  linarith only [hh,sq_nonneg (costScale w β*C)]

lemma step {x : T} (i : Fin 3) (hx : grid 0 (tail (x,i)) ≤ n+1)
    (hy : grid 0 (head (x,i)) ≤ n+1) :
    |angle X 0 (head (x,i)) - angle X 0 (tail (x,i))| ≤ 600*(costScale w β*C) := by
  have ha := h.near hw hb hx (e := (x,i)) ((star_end _ _).mpr (.inl rfl))
  have hb' := h.near hw hb hy (e := (x,i)) ((star_end _ _).mpr (.inr rfl))
  rw [abs_le] at ha hb' ⊢
  constructor <;> linarith only [ha,hb']

end LocalBound

lemma signed_chain (f : ℤ → ℝ) (n : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hs : ∀ i : ℤ, |i| ≤ n → |f (i+1)-f i| ≤ B) (i : ℤ) (hi : |i| ≤ n) :
    |f i - f 0| ≤ n*B := by
  have hh : |f i - f 0| ≤ (|i|:ℤ)*B := by
    induction i using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have h := (abs_sub_le _ (f k) _).trans
        (add_le_add (hs k (by rw [abs_le] at hi ⊢; omega)) (ih (by rw [abs_le] at hi ⊢; omega)))
      apply h.trans_eq
      rw [abs_of_nonneg (by omega : 0 ≤ (k:ℤ)+1),abs_of_nonneg (by omega : 0 ≤ (k:ℤ))]
      push_cast; ring
    | pred k ih =>
      have h := hs (-(k:ℤ)-1) hi
      rw [sub_add_cancel,abs_sub_comm] at h
      apply ((abs_sub_le _ _ _).trans (add_le_add h (ih (by rw [abs_le] at hi ⊢; omega)))).trans_eq
      rw [abs_of_nonpos (by omega : -(k:ℤ)-1 ≤ 0),abs_neg,abs_of_nonneg (by omega : 0 ≤ (k:ℤ))]
      push_cast; ring
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hB)

set_option maxHeartbeats 500000 in
theorem twist_diff (hw : 0 < w) (hb : 0 < β) (h : LocalBound w β X n C)
    (i : Fin 3) (u : T) (hu : grid 0 u ≤ n) :
    |twist X (0,i) - twist X (u,0)| ≤ 2000*(n+1)*(costScale w β*C) := by
  have hc := mul_nonneg (costScale_nn w β) h.nn
  have hz : grid 0 (tail ((0:T),i)) ≤ n+1 := by
    fin_cases i <;> simp [tail,a,grid_le]; omega
  have h₁ : |twist X (0,i)-angle X 0 0| ≤ 900*(costScale w β*C) := by
    have ha := h.near hw hb hz (e := (0,i)) ((star_end _ _).mpr (.inl rfl))
    have ht : |angle X 0 (tail ((0:T),i))-angle X 0 0| ≤ 600*(costScale w β*C) := by
      by_cases hi : i = 2
      · subst i
        simpa [head,tail] using h.step hw hb (x := 0) 0 (by simp [tail])
          (by simp [head,a,grid_le]; omega)
      · simp [tail,hi]; positivity
    linarith only [ha,ht,abs_sub_le (twist X (0,i)) (angle X 0 (tail (0,i))) (angle X 0 0)]
  have h₂ := h.near hw hb (show grid 0 u ≤ n+1 by omega) (e := (u,0))
    ((star_end _ _).mpr (.inl (by simp [tail])))
  simp only [grid_le,Prod.fst_zero,Prod.snd_zero,sub_zero] at hu
  have hp := signed_chain (fun l => angle X 0 (l,0)) n (600*(costScale w β*C))
    (by positivity) (fun l hl => by
      simpa [head,tail,a] using h.step hw hb (x := (l,0)) 0
        (by simp [tail,grid_le]; omega) (by simp [head,grid_le,a,abs_le]; rw [abs_le] at hl; omega)) u.1 hu.1
  have hq := signed_chain (fun l => angle X 0 (u.1,l)) n (600*(costScale w β*C))
    (by positivity) (fun l hl => by
      simpa [head,tail,b] using h.step hw hb (x := (u.1,l)) 1
        (by simp [tail,grid_le]; omega) (by simp [head,grid_le,b,abs_le]; simp only [abs_le] at hl hu; omega)) u.2 hu.2
  rw [abs_le] at hp hq h₁ h₂ ⊢
  rw [show ((0,0):T) = 0 from rfl] at hp
  simp only [Prod.mk.eta] at hq
  constructor <;> linarith only [hp,hq,h₁,h₂,hc,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hc]

end Melting.Fine.Scalar

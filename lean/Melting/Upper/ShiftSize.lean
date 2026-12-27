import Melting.Upper.Rotation

noncomputable section
open Orientation Real Finset
namespace Melting.Upper.Twist
open Gaussian

abbrev EdgeSet (m : ℕ) := ↥(edges (hex m))
abbrev FaceSet (m : ℕ) := ↥(faces (hex m))
abbrev MatrixAt (m : ℕ) := coeff (hex m)

lemma rows (m : ℕ) : RowsOK (MatrixAt m) := ⟨coeff_row _,coeff_col _⟩

lemma lift_sub {E : Type} (x y : E → V) :
    liftArray (x-y) = liftArray x - liftArray y := by funext e; simp [liftArray]

lemma lift_scale {E : Type} (r : ℝ) (x : E → V) :
    liftArray (r • x) = (r:ℂ) • liftArray x := by funext e; simp [liftArray,liftR]

lemma lift_norm_eq {E : Type} [Fintype E] (x : E → V) : ‖liftArray x‖ = ‖x‖ :=
  Cauchy.reEmbed_norm x

lemma coords_cart (x : V) : latticeCoords (cart x) = x := by
  have h : √(3:ℝ) ≠ 0 := by positivity
  ext <;> simp [latticeCoords,cart] <;> field_simp; ring

lemma coords_sub (x y : V) : latticeCoords (x-y) = latticeCoords x-latticeCoords y := by
  ext <;> simp [latticeCoords] <;> ring
lemma coords_add (x y : V) : latticeCoords (x+y) = latticeCoords x+latticeCoords y := by
  ext <;> simp [latticeCoords] <;> ring

lemma inc_embed {Λ : Region} (x : BondArray Λ) (f : ↥(faces Λ)) :
    incidence (coeff Λ) (liftArray x) f = liftR (latticeCoords (curl (embed x) f)) := by
  let X := fun e => liftR (latticeCoords (embed x e))
  have hx (e) (he : e ∉ edges Λ) : X e = 0 := by simp [X,embed,he,latticeCoords,liftR]
  have he : liftArray x = fun e : ↥(edges Λ) => X e := by
    funext e; simp [X,liftArray,embed,e.prop,coords_cart]
  rw [he,incidence_curl Λ X hx]
  simp only [curl,X]
  split <;> simp [coords_sub,coords_add]

lemma inc_energy {Λ : Region} (x : BondArray Λ) :
    l2 (incidence (coeff Λ) (liftArray x)) ≤ 2*Gaussian.cost x := by
  unfold Gaussian.cost quad
  have h : 0 ≤ ∑ e ∈ edges Λ, P (embed x) e ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h) (by norm_num : (0:ℝ) ≤ 2))
  rw [sum_subtype (faces Λ) (fun _ => Iff.rfl),mul_sum]
  exact sum_le_sum fun i _ => by rw [inc_embed,norm_liftR]; exact norm_coords _

lemma op_energy {Λ : Region} (x : BondArray Λ) :
    l2 (liftArray (op x)) ≤ 14 * Gaussian.cost x := by
  simp only [l2,liftArray,norm_liftR]
  linarith only [inner_lower (op x),op_bound x]

def shiftCurl (m : ℕ) (r : ℝ) :=
  incidence (MatrixAt m) (liftArray (D (shift m r)))

lemma damping_lift {Λ : Region} (x : BondArray Λ) :
    liftArray (D x) = liftArray x - ((1/14:ℝ):ℂ) • liftArray (op x) := by
  rw [D,lift_sub,lift_scale]

variable {m : ℕ} (hm : Large m)
include hm

lemma op_small (r : ℝ) : ‖liftArray (op (shift m r))‖ ≤ 16*|r|/√m := by
  rw [lift_norm_eq,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have ht (h : Face → V) : dual h i = h (leftFace i) - h (rightFace i) := by
    obtain ⟨⟨x,k⟩,_⟩ := i
    fin_cases k <;> simp [dual,leftFace,rightFace]
  rw [op,shift_P hm,zero_smul,zero_add,ht,coords_sub]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (curl_small hm _ _) (curl_small hm _ _)).trans
  exact le_of_eq (by ring)

lemma curl_sup (r : ℝ) : ‖shiftCurl m r‖ ≤ 12*|r|/√m := by
  let X := shift m r
  have hu : ‖incidence (MatrixAt m) (liftArray X)‖ ≤ 8*|r|/√m := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [inc_embed,norm_liftR]
    exact curl_small hm _ _
  have ho := inc_bound (MatrixAt m) (by norm_num) (rows m).row (liftArray (op X))
  rw [shiftCurl,damping_lift,map_sub,map_smul]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/14)]
  have he : 0 ≤ |r|/√m := by positivity
  have hh : ‖liftArray (op X)‖ ≤ 16*|r|/√m := op_small hm _
  change ‖incidence (MatrixAt m) (liftArray X)‖ + _ ≤ _
  apply (add_le_add hu (mul_le_mul_of_nonneg_left (ho.trans
    (mul_le_mul_of_nonneg_left hh (by norm_num))) (by norm_num : (0:ℝ) ≤ 1/14))).trans
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

lemma curl_energy (r : ℝ) : l2 (shiftCurl m r) ≤ 17280*r^2*(1+log m) := by
  let X := shift m r
  have ho := inc_l2 (MatrixAt m) (rows m).col (rows m).row (by norm_num) (liftArray (op X))
  rw [shiftCurl,damping_lift,map_sub,map_smul]
  apply (l2_sub _ _).trans
  rw [l2_smul]
  have hX : Gaussian.cost X ≤ 3456*r^2*(1+log m) := cost hm r
  change 2*l2 (incidence (MatrixAt m) (liftArray X)) +
    2*((1/14:ℝ)^2*l2 (incidence (MatrixAt m) (liftArray (op X)))) ≤ _
  have hi : l2 (incidence (MatrixAt m) (liftArray X)) ≤ 2*Gaussian.cost X := inc_energy X
  linarith only [ho,hX,hi,op_energy X,show 0 ≤ Gaussian.cost X from quad_nonneg _ _]

lemma uniform_gain {L : ℕ} (hL : 0 < L) {α : ℝ} (ha : α ≠ 0) {s r : ℝ}
    (hs : 0 < s) (hr : α*r = |α| *s) :
    shiftGain L m α s ≤ source (hex m) (α/L) (shift m r) := by
  rw [source_gain hm,shiftGain]
  have he : α/L * (r*height m 0) = (|α| *s/L)*height m 0 := by rw [← hr]; ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (height_source hm) (by positivity)

end Melting.Upper.Twist

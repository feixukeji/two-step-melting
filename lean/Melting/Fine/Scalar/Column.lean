import Melting.Fine.Scalar.Centered

/-! Constant fields and the projection onto the constant longitudinal
charge component, with both triangle orientations included. -/
noncomputable section
open Orientation Real Finset Filter
open scoped RealInnerProductSpace Classical Topology
namespace Melting.Fine.Scalar

abbrev Cell := Channel → ℝ
def column (n : ℕ) : Cell →ₗ[ℝ] Output n where
  toFun c := WithLp.toLp 2 fun i => c i.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def facesVec : V →ₗ[ℝ] Cell where
  toFun v := faceBlock v v
  map_add' _ _ := by funext i; cases i <;> simp [faceBlock,coord]; split <;> simp
  map_smul' _ _ := by funext i; cases i <;> simp [faceBlock,coord]
def faceVec (n : ℕ) := (column n).comp facesVec
def denom (n : ℕ) := 2*((pad n).card:ℝ)
def repeatCell (c : Point → Cell) : Family := fun s _ => column _ (c s)
def repeatFace (e : Point → V) : Family := fun s _ => faceVec _ (e s)
def ray (s : Point) := direction s.1

variable {n m : ℕ} {B : ℝ} {F G : Family}
lemma ray_unit : ∀ᶠ s in bulk, Orientation.sq (ray s) = 1 :=
  eventually_k (P := fun k => Orientation.sq (direction k) = 1)
    (by filter_upwards [self_mem_nhdsWithin] with k hk; exact direction_unit hk)

lemma column_apply (c : Cell) (i : Index n) : column n c i = c i.2 := rfl
lemma denom_eq (n : ℕ) : denom n = 2*(n+2:ℝ)^2 := by simp [denom,pad,box_size]; ring
lemma denom_pos (n : ℕ) : 0 < denom n := by rw [denom_eq]; positivity
lemma width_le (n : ℕ) : width n ≤ √(denom n) := by
  apply le_sqrt_of_sq_le; rw [denom_eq,width]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
lemma sqrt_le (n : ℕ) : √(denom n) ≤ 3*width n := by
  rw [sqrt_le_iff,denom_eq,width]
  exact ⟨by positivity,by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩

def up (c : Cell) (j : Bool) : V := (c (.inr (j,0)),c (.inr (j,1)))
def middle (c : Cell) := (1/2:ℝ) • (up c true+up c false)
lemma up_face (e : V) (j : Bool) : up (facesVec e) j = e := by simp [up,facesVec,faceBlock,coord]
lemma middle_face (e : V) : middle (facesVec e) = e := by
  rw [middle,up_face,up_face,← two_smul ℝ,smul_smul,one_div,inv_mul_cancel₀ two_ne_zero,one_smul]

lemma col_inner (n : ℕ) (c : Cell) (e : V) :
    ⟪column n c,faceVec n e⟫ = denom n * dot (middle c) e := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  simp only [faceVec,LinearMap.comp_apply,column_apply,RCLike.inner_apply,conj_trivial,
    sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,Fintype.sum_sum_type,
    Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_two]
  simp [facesVec,faceBlock,coord,denom,dot,middle,up]; ring

lemma face_inner (n : ℕ) (e f : V) : ⟪faceVec n e,faceVec n f⟫ = denom n * dot e f := by
  change ⟪column n (facesVec e),faceVec n f⟫ = _
  rw [col_inner,middle_face]
lemma face_unit (n : ℕ) {e : V} (he : Orientation.sq e = 1) : ‖faceVec n e‖ = √(denom n) := by
  rw [← sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq,face_inner,
    show dot e e = 1 from he,mul_one]

lemma repeat_simple {c : Point → Cell} (hb : 0 ≤ B)
    (h : ∀ᶠ s in bulk, ∀ i, |c s i| ≤ B) : Simple (repeatCell c) := by
  refine ⟨0,B,hb,?_⟩
  filter_upwards [h] with s hs
  exact ⟨hb,fun _ i => hs i.2,fun _ _ _ _ _ _ _ _ => rfl⟩

lemma face_simple {e : Point → V} (h : ∀ᶠ s in bulk, Orientation.sq (e s) = 1) :
    Simple (repeatFace e) := by
  apply repeat_simple (c := fun s => facesVec (e s)) zero_le_one
  filter_upwards [h] with s hs
  intro i
  cases i with
  | inl j => simp [facesVec,faceBlock]
  | inr j => simpa [facesVec,faceBlock] using coord_small hs j.2

def uptake (X : Field n m) (e : V) : ℝ := ⟪avg X,faceVec n e⟫/denom n
def rank (F : Family) : Family := fun s => uptake (F s) (ray s) • repeatFace ray s

lemma uptake_add (X Y : Field n m) (e : V) :
    uptake (X+Y) e = uptake X e + uptake Y e := by
  change uptake (fun i => X i+Y i) _ = _
  rw [uptake,avg_add,inner_add_left,add_div]; rfl
lemma uptake_smul (X : Field n m) (e : V) (c : ℝ) :
    uptake (c • X) e = c * uptake X e := by
  change uptake (fun i => c • X i) _ = _
  rw [uptake,avg_smul,real_inner_smul_left,mul_div_assoc]; rfl
lemma uptake_sub (X Y : Field n m) (e : V) :
    uptake (X-Y) e = uptake X e - uptake Y e := by
  change uptake (fun i => X i-Y i) _ = _
  rw [uptake,avg_sub,inner_sub_left,sub_div]; rfl

lemma uptake_bound (X : Field n m) {e : V} (he : Orientation.sq e = 1) :
    |uptake X e| * √(denom n) ≤ rms X * width n := by
  have hp := sqrt_pos.mpr (denom_pos n)
  rw [uptake,abs_div,abs_of_pos (denom_pos n),div_mul_eq_mul_div,
    div_le_iff₀ (denom_pos n)]
  apply (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) hp.le).trans
  rw [face_unit _ he,mul_assoc,mul_self_sqrt (denom_pos n).le]
  exact mul_le_mul_of_nonneg_right (rms_mean _) (denom_pos _).le
lemma uptake_le (X : Field n m) {e : V} (he : Orientation.sq e = 1) : |uptake X e| ≤ rms X :=
  le_of_mul_le_mul_right ((uptake_bound X he).trans
    (mul_le_mul_of_nonneg_left (width_le _) (rms_nn _))) (sqrt_pos.mpr (denom_pos _))

lemma rank_add (F G : Family) : rank (F+G) = rank F + rank G := by
  funext s; rw [rank,Pi.add_apply,uptake_add,add_smul]; rfl
lemma rank_dist (F G : Family) (s : Point) (hs : Orientation.sq (ray s) = 1) :
    rms (rank F s-rank G s) ≤ rms (F s-G s) := by
  rw [rank,rank,← sub_smul,← uptake_sub,rms_smul]
  unfold repeatFace
  rw [rms_const,face_unit _ hs,
    ← mul_div_assoc,div_le_iff₀ (width_pos _)]
  exact uptake_bound _ hs
lemma rank_column (c : Point → Cell) : rank (repeatCell c) =
    fun s => dot (middle (c s)) (ray s) • repeatFace ray s := by
  funext s
  unfold rank uptake repeatCell
  rw [avg_const,col_inner,mul_div_cancel_left₀ _ (denom_pos _).ne']

lemma Near.rank (h : Near F G) : Near (Scalar.rank F) (Scalar.rank G) := by
  intro ε he
  filter_upwards [h ε he,ray_unit] with s hs ht
  exact (rank_dist _ _ _ ht).trans hs

end Melting.Fine.Scalar

import Melting.Fine.Scalar.Propagation

/-! A uniform fourth moment permits truncating the one-site random
walk independently of the number of time steps. -/
noncomputable section
open Orientation Real Finset Filter
open scoped RealInnerProductSpace Classical
namespace Melting.Fine.Scalar
variable {n m : ℕ}

section Moments
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def walkSum (i : ι) (x : History m (Signs ι)) := ∑ j, sign i (x j)

lemma walk_even (i : ι) (f : ℝ → ℝ) :
    avg (fun x : History (m+1) (Signs ι) => f (walkSum i x)) =
      avg (fun x : History m (Signs ι) => (f (1+walkSum i x)+f (-1+walkSum i x))/2) := by
  have he (t : ℝ) : avg (fun z => f (sign i z+t)) = (f (1+t)+f (-1+t))/2 := by
    have ht := avg_equiv (negate ι) (fun z => f (sign i z+t))
    have hh (z) : f (sign i (negate ι z)+t) + f (sign i z+t) = f (1+t)+f (-1+t) := by
      rw [sign_neg]; unfold sign; split <;> ring
    have hs := congrArg (avg (I := Signs ι)) (funext hh)
    rw [avg_add,avg_const,ht] at hs
    linarith only [hs]
  have hh (z) (x : History m (Signs ι)) : walkSum i (push z x) = sign i z+walkSum i x := by
    simp [walkSum,Fin.sum_univ_succ,push]
  rw [avg_push,avg_comm]
  simp_rw [hh,he]

lemma walk_moments (i : ι) (m : ℕ) :
    avg (fun x : History m (Signs ι) => walkSum i x ^ 2) = m ∧
    avg (fun x : History m (Signs ι) => walkSum i x ^ 4) ≤ 3*(m:ℝ)^2 := by
  induction m with
  | zero => simp [walkSum]
  | succ m ih =>
    rw [walk_even (f := fun x => x^2) i,walk_even (f := fun x => x^4) i]
    simp only [show ∀ x : ℝ, ((1+x)^2+(-1+x)^2)/2 = 1+x^2 by intros; ring,
      show ∀ x : ℝ, ((1+x)^4+(-1+x)^4)/2 = 1+6*x^2+x^4 by intros; ring,
      avg_add,avg_mul,avg_const,ih.1,Nat.cast_succ]
    constructor <;> linarith only [ih.2]

def coin (i : ι) (x : History m (Signs ι)) := mesh m * walkSum i x
lemma coin_fourth (i : ι) {m : ℕ} (hm : 0 < m) :
    avg (fun x : History m (Signs ι) => coin i x ^ 4) ≤ 3 := by
  simp only [coin,mul_pow,avg_mul]
  apply (mul_le_mul_of_nonneg_left (walk_moments i m).2 (by positivity :
    0 ≤ mesh m ^ 4)).trans
  exact le_of_eq (by linear_combination 3*congrArg (fun a : ℝ => a^2) (mesh_time hm))
end Moments

def coins (n m : ℕ) : Field n m := fun ω => WithLp.toLp 2 (fun i => coin i ω)
def clipped (B : ℝ) (n m : ℕ) : Field n m := fun ω =>
  WithLp.toLp 2 fun i => if |coin i ω| ≤ B then coin i ω else 0

lemma clipped_local {B : ℝ} (hb : 0 ≤ B) (n m : ℕ) : Cylinder 0 B (clipped B n m) := by
  refine ⟨hb,?_,?_⟩
  · intro ω i
    simp only [clipped,WithLp.ofLp_toLp]
    split
    · assumption
    · simpa
  intro x y _ _ ω η he i
  have ht : coin (x,i) ω = coin (y,i) η := by
    simp only [coin,walkSum,sign,he x y (by simp) (by simp) i]
  simp only [clipped,WithLp.ofLp_toLp,ht]

lemma clipped_error {B : ℝ} (hb : 0 < B) (n m : ℕ) :
    rms (coins n m-clipped B n m) ≤ 12/B := by
  rw [rms_le (by positivity),rms_energy]
  have he (i : Index n) (ω : Path n m) :
      ((coins n m-clipped B n m) ω i)^2 ≤ (B^2)⁻¹*coin i ω^4 := by
    simp only [coins,clipped,Pi.sub_apply,PiLp.sub_apply]
    split
    · rw [sub_self,zero_pow (by decide : 2 ≠ 0)]; positivity
    next h =>
      rw [sub_zero,le_inv_mul_iff₀ (by positivity)]
      have hh := pow_le_pow_left₀ hb.le (le_of_not_ge h) 2
      rw [sq_abs] at hh
      exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq (by ring)
  have hh (i : Index n) : avg (fun ω => ((coins n m-clipped B n m) ω i)^2) ≤ (B^2)⁻¹*3 := by
    apply (avg_mono (he i)).trans
    rw [avg_mul]
    exact mul_le_mul_of_nonneg_left (coin_fourth _ (Nat.succ_pos m)) (by positivity)
  apply (sum_le_sum (s := univ) fun i _ => hh i).trans
  rw [sum_const,nsmul_eq_mul,card_univ]
  grw [index_le]
  field_simp
  nlinarith [sq_nonneg (width n)]

def iid : Family := fun s => coins s.2.1 s.2.2
lemma iid_regular : RegularField iid := by
  intro ε he
  have hb : 0 < 12/ε := by positivity
  refine ⟨fun s => clipped (12/ε) s.2.1 s.2.2,⟨0,_,hb.le,
    .of_forall fun _ => clipped_local hb.le _ _⟩,.of_forall fun _ =>
      (clipped_error hb _ _).trans_eq (by field_simp)⟩

lemma white_coord (i : Index n) (z : Signs (Index n)) :
    white (EuclideanSpace.basisFun (Index n) ℝ) z i = sign i z := by
  rw [← unit_inner,white,sum_inner]
  simp only [real_inner_smul_left,unit_inner,show ∀ j, EuclideanSpace.basisFun (Index n) ℝ j =
    unit n j from fun _ => rfl,unit_entry,mul_ite,mul_one,mul_zero]
  simp

lemma coins_eq (ω : Path n m) :
    coins n m ω = mesh (m+1) • ∑ j, white (EuclideanSpace.basisFun (Index n) ℝ) (ω j) := by
  ext i
  rw [← unit_inner,← unit_inner,real_inner_smul_left,sum_inner]
  simp only [unit_inner,white_coord,coins,coin,walkSum]

end Melting.Fine.Scalar

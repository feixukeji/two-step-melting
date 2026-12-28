import Melting.Fine.Scalar.Cylinder

/-! The covariance of a centered local field is bounded by a scalar
multiple of the identity. The scalar does not involve the number of
time steps or the number of sites in the box. -/
noncomputable section
open Orientation Real Finset Filter
open Melting.Upper (grid_symm grid_triangle grid_self square mem_square)
open scoped RealInnerProductSpace Classical
namespace Melting.Fine.Scalar
local notation "ρ" => Melting.Upper.grid
variable {n m d : ℕ} {X : Field n m} {B : ℝ}

def depends (d : ℕ) (i : Index n) (X : Path n m → ℝ) :=
  ∀ ω η, (∀ j ∈ neighbors n d i.1, ∀ t, ω t j = η t j) → X ω = X η

lemma independent_swap {I : Type} [Fintype I] [Nonempty I] {f g : I → ℝ}
    (e : Equiv.Perm (I × I)) (he : ∀ a b, f (e (a,b)).1 = f a)
    (hh : ∀ a b, g (e (a,b)).1 = g b) :
    avg (fun i => f i * g i) = avg f * avg g := by
  have ht := avg_equiv e (fun p => f p.1*g p.1)
  rw [avg_prod,avg_prod (fun p : I × I => f p.1*g p.1)] at ht
  simp only [he,hh,avg_const,avg_mul] at ht
  rw [← ht,mul_comm (avg f),← avg_mul]
  exact congrArg avg (funext fun _ => mul_comm _ _)

lemma independent {i j : Index n} {f g : Path n m → ℝ} (hf : depends d i f)
    (hg : depends d j g) (h : 2*d < ρ i.1 j.1) :
    avg (fun ω => f ω * g ω) = avg f * avg g := by
  let take := fun (ω η : Path n m) t k => if k ∈ neighbors n d i.1 then ω t k else η t k
  let swap : Equiv.Perm (Path n m × Path n m) :=
    { toFun p := (take p.1 p.2,take p.2 p.1)
      invFun p := (take p.1 p.2,take p.2 p.1)
      left_inv := by intro p; ext t k <;> simp [take] <;> split <;> simp_all
      right_inv := by intro p; ext t k <;> simp [take] <;> split <;> simp_all }
  have he (ω η) : f (take ω η) = f ω := hf _ _ (fun k hk t => by simp [take,hk])
  have hh (ω η) : g (take ω η) = g η := by
    apply hg
    intro k hk t
    have hn : k ∉ neighbors n d i.1 := by
      intro ha
      have h₁ := (mem_filter.mp ha).2
      have h₂ := (mem_filter.mp hk).2
      rw [grid_symm] at h₂
      have := grid_triangle i.1 k.1 j.1; omega
    simp [take,hn]
  exact independent_swap swap he hh

structure Centered (d : ℕ) (B : ℝ) (X : Field n m) : Prop where
  nn : 0 ≤ B
  bound : ∀ ω, Uniform B (X ω)
  zero : ∀ i, avg (fun ω => X ω i) = 0
  localAt : ∀ i, depends d i (fun ω => X ω i)

def varianceScale (d : ℕ) (B : ℝ) := √(volumeBound (2*d))*B
lemma varianceScale_nn (d : ℕ) (hb : 0 ≤ B) : 0 ≤ varianceScale d B :=
  mul_nonneg (sqrt_nonneg _) hb

lemma Centered.variance (h : Centered d B X) (u : Output n) :
    avg (fun ω => ⟪u,X ω⟫^2) ≤ (varianceScale d B * ‖u‖)^2 := by
  let f := fun i j : Index n => avg fun ω => X ω i * X ω j
  let b := fun i j : Index n => if ρ i.1 j.1 ≤ 2*d then (u i)^2*B^2 else 0
  have hb (i j) : u i*u j*f i j ≤ (b i j+b j i)/2 := by
    by_cases ht : ρ i.1 j.1 ≤ 2*d
    · have hs : |f i j| ≤ B^2 := by
        apply abs_avg_le
        intro ω
        rw [abs_mul,pow_two]
        exact mul_le_mul (h.bound _ _) (h.bound _ _) (abs_nonneg _) h.nn
      rw [show b i j = _ from ite_eq_left ht,show b j i = _ from ite_eq_left
        (show ρ j.1 i.1 ≤ 2*d by rwa [grid_symm])]
      apply (le_abs_self _).trans
      rw [abs_mul,abs_mul]
      apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ |u i| * |u j|)).trans
      have hh := sq_nonneg (|u i|-|u j|)
      rw [sub_sq,sq_abs,sq_abs] at hh
      linarith only [mul_nonneg hh (sq_nonneg B)]
    · have hz : f i j = 0 := by
        unfold f
        rw [independent (h.localAt i) (h.localAt j) (lt_of_not_ge ht),h.zero,zero_mul]
      simp only [b,hz,grid_symm j.1 i.1,ite_eq_right ht]; norm_num
  have he (ω) : ⟪u,X ω⟫^2 = ∑ i, ∑ j, u i*u j*(X ω i*X ω j) := by
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,pow_two,sum_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he,avg_sum,avg_mul]
  apply (sum_le_sum fun i _ => sum_le_sum fun j _ => hb i j).trans
  simp only [← sum_div,sum_add_distrib]
  rw [sum_comm (f := fun i j => b j i),add_self_div_two]
  rw [varianceScale,mul_pow,mul_pow,sq_sqrt (volume_pos _).le,
    EuclideanSpace.real_norm_sq_eq,mul_sum]
  apply sum_le_sum
  intro i _
  unfold b
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (volume_le n (2*d) i.1) (by positivity :
    0 ≤ u i ^ 2 * B ^ 2)).trans_eq (by ring)

def restrictDeep (d : ℕ) (u : Output n) : Output n :=
  WithLp.toLp 2 fun i => if Deep d i.1 then u i else 0

lemma restrict_in {i : Index n} (hi : Deep d i.1) (u : Output n) : restrictDeep d u i = u i :=
  ite_eq_left hi
lemma restrict_out {i : Index n} (hi : ¬Deep d i.1) (u : Output n) : restrictDeep d u i = 0 :=
  ite_eq_right hi

def centered (d : ℕ) (X : Field n m) (ω) := restrictDeep d (X ω-avg X)
lemma Cylinder.center (h : Cylinder d B X) : Cylinder d (2*B) (centered d X) ∧
    Centered d (2*B) (centered d X) := by
  have hb := h.nn
  have hc : Cylinder d (2*B) (centered d X) := by
    refine ⟨by positivity,?_,?_⟩
    · intro ω i
      by_cases hi : Deep d i.1
      · rw [centered,restrict_in hi,PiLp.sub_apply,avg_coord]
        exact (abs_sub _ _).trans ((add_le_add (h.bound _ _)
          (abs_avg_le fun _ => h.bound _ _)).trans_eq (two_mul _).symm)
      rw [centered,restrict_out hi,abs_zero]; positivity
    intro x y hx hy ω η he i
    rw [centered,centered,restrict_in (i := (x,i)) hx,restrict_in (i := (y,i)) hy,
      PiLp.sub_apply,PiLp.sub_apply,h.equal _ _ hx hy _ _ he i,h.mean hx hy]
  refine ⟨hc,hc.nn,hc.bound,?_,?_⟩
  · intro i
    by_cases hi : Deep d i.1
    · simp only [centered,restrict_in hi,PiLp.sub_apply,avg_sub,avg_const,avg_coord,sub_self]
    simp only [centered,restrict_out hi,avg_const]
  · intro i ω η he
    by_cases hi : Deep d i.1
    · apply hc.equal _ _ hi hi ω η _ i.2
      intro z z' hz he' j t
      rw [sub_self,add_zero] at he'
      rw [Subtype.ext he']
      exact he (z,j) (mem_filter.mpr ⟨mem_univ _,hz⟩) t
    simp only [centered,restrict_out hi]

end Melting.Fine.Scalar

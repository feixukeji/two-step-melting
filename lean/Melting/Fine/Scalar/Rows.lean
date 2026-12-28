import Melting.Fine.Scalar.Insert

/-! Interior rows. The projection row is approximated in Euclidean
norm by a fixed finite row, using the supremum of the diagonal. -/
noncomputable section
open Orientation Real Finset
open Melting.Upper (grid_le grid_symm square mem_square)
open scoped Classical RealInnerProductSpace
namespace Melting.Fine.Scalar
local notation "ρ" => Melting.Upper.grid

variable {m n d : ℕ} {x y : ↥(pad n)} {w β r : ℝ} {X Y : Output n}

def stencil (d : ℕ) (F : Output n → Output n) :=
  ∀ x y, Deep d x → Deep d y → ∀ X Y, Agree d x y X Y → ∀ i, F X (x,i) = F Y (y,i)

def row (D : Output n →ₗ[ℝ] Output n) (i : Index n) := vector ((EuclideanSpace.proj i).toLinearMap.comp D)
lemma row_eq (D : Output n →ₗ[ℝ] Output n) (i : Index n) (X : Output n) :
    ⟪row D i,X⟫ = D X i := vector_test _ _

lemma row_norm {D : Output n →ₗ[ℝ] Output n} (h : ∀ X, ‖D X‖ ≤ ‖X‖) (i : Index n) :
    ‖row D i‖ ≤ 1 := by
  apply norm_bound zero_le_one
  intro v
  rw [row_eq,one_mul]
  exact ((loc_entry (mem_univ i) (D v)).trans (loc_le _ _)).trans (h _)

def fromRows (u : Index n → Output n) : Output n →ₗ[ℝ] Output n where
  toFun v := WithLp.toLp 2 fun i => ⟪u i,v⟫
  map_add' _ _ := by ext; simp [inner_add_right]
  map_smul' _ _ := by ext; simp [real_inner_smul_right]

lemma row_from (u : Index n → Output n) (i : Index n) : row (fromRows u) i = u i := by
  apply ext_inner_right ℝ
  intro v
  rw [row_eq]; rfl

lemma placed_inner (hx : Deep (m+1) x) (z : ↥(pad m)) (Z : Output m) (X : Output n) :
    ⟪place n (x.val-z.val) Z,X⟫ =
      ∑ i : Index m, fill n X (i.1.val+(x.val-z.val)) i.2 * Z i := by
  let t := x.val-z.val
  let f : Index m → Index n := fun i => (⟨i.1.val+t,domain_pad _ (hx.fits z _ i.1.prop)⟩,i.2)
  have hi : Function.Injective f := by
    intro i j he
    exact Prod.ext (Subtype.ext (add_right_cancel
      (show i.1.val+t = j.1.val+t from congrArg (fun a : Index n => a.1.val) he)))
      (congrArg (fun k : Index n => k.2) he)
  rw [PiLp.inner_apply,← sum_subset (subset_univ (univ.image f)) (by
    intro i _ hn
    have hs : i.1.val-t ∉ pad m := fun he => hn (mem_image.mpr
      ⟨(⟨_,he⟩,i.2),mem_univ _,by simp [f]⟩)
    simp [place,fill,show i.1.val-(x.val-z.val) ∉ pad m from hs]),sum_image hi.injOn]
  apply sum_congr rfl
  intro i _
  have hm := domain_pad _ (hx.fits z _ i.1.prop)
  simp [place,f,fill,t,i.1.prop,hm]

lemma agree_inner (hx : Deep d x) (hy : Deep d y) (he : Agree d x y X Y)
    (z : ↥(pad m)) (Z : Output m) (hd : m+1 ≤ d) :
    ⟪place n (x.val-z.val) Z,X⟫ = ⟪place n (y.val-z.val) Z,Y⟫ := by
  rw [placed_inner (hx.mono hd),placed_inner (hy.mono hd)]
  apply sum_congr rfl
  intro i _
  rw [he _ (by rw [step_grid]; exact (pad_dist z.prop i.1.prop).trans hd),
    show i.1.val + (x.val-z.val) + (y.val-x.val) = i.1.val + (y.val-z.val) by abel]

namespace Parameters
variable (p : Parameters w β r)

lemma proj_row (i : Index n) : row (p.A n).proj i = (p.A n).proj (unit n i) := by
  apply ext_inner_right ℝ
  intro X
  rw [row_eq,real_inner_comm,Frame.proj_symm,real_inner_comm,unit_inner]

lemma cov_row (i : Index n) : row (p.A n).localCov i = (p.A n).localCov (unit n i) := by
  apply ext_inner_right ℝ
  intro X
  rw [row_eq,real_inner_comm,Frame.local_symm,real_inner_comm,unit_inner]

def center4 : ↥(pad 4) := ⟨(2,2),by simp [pad,box_mem]⟩
lemma deep4 : Deep 2 center4 := by
  intro z hz
  simp [mem_square,grid_le,abs_le,center4,domain,box_mem] at hz ⊢; omega

lemma cov_stencil (n : ℕ) : stencil 5 (p.A n).localCov := by
  intro x y hx hy X Y he i
  rw [← row_eq,← row_eq _ (y,i),cov_row,cov_row,
    p.cov_move (hx.fits center4) deep4 _ (by simp),p.cov_move (hy.fits center4) deep4 _ (by simp)]
  exact agree_inner hx hy he _ _ le_rfl

lemma proj_sup (i : Channel) {ε : ℝ} (he : 0 < ε) :
    ∃ m, ∃ z : ↥(pad m), ∀ n, ∀ x : ↥(pad n),
      ‖(p.A n).proj (unit n (x,i))‖^2 - ‖(p.A m).proj (unit m (z,i))‖^2 ≤ ε^2 := by
  let S := {a : ℝ | ∃ n, ∃ x : ↥(pad n), a = ‖(p.A n).proj (unit n (x,i))‖^2}
  have hb : BddAbove S := by
    refine ⟨1,?_⟩
    rintro _ ⟨n,x,rfl⟩
    simpa only [unit,OrthonormalBasis.norm_eq_one,one_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (p.norm_proj (unit n (x,i))) 2
  obtain ⟨a,⟨m,z,rfl⟩,ha⟩ := exists_lt_of_lt_csSup
    (show S.Nonempty from ⟨_,4,center4,rfl⟩) (sub_lt_self (sSup S) (pow_pos he 2))
  refine ⟨m,z,fun n x => ?_⟩
  linarith only [ha,le_csSup hb (show ‖(p.A n).proj (unit n (x,i))‖^2 ∈ S from ⟨n,x,rfl⟩)]

lemma proj_stencil {ε : ℝ} (he : 0 < ε) :
    ∃ d, ∀ n, ∃ D : Output n →ₗ[ℝ] Output n, stencil d D ∧
      ∀ x, Deep d x → ∀ i, ‖row (p.A n).proj (x,i)-row D (x,i)‖ ≤ ε := by
  choose m z hm using fun i => p.proj_sup i he
  let d := univ.sup fun i => m i + 1
  have hd (i) : m i + 1 ≤ d := le_sup (f := fun i => m i + 1) (mem_univ i)
  refine ⟨d,fun n => ?_⟩
  let u := fun i => (p.A (m i)).proj (unit _ (z i,i))
  let a := fun j : Index n => place n (j.1.val-(z j.2).val) (u j.2)
  refine ⟨fromRows a,fun x y hx hy X Y h i => agree_inner hx hy h (z i) (u i) (hd i),?_⟩
  intro x hx i
  rw [proj_row,row_from]
  apply (sq_le_sq₀ (norm_nonneg _) he.le).mp
  exact (p.proj_move ((hx.mono (hd i)).fits (z i)) (z i) x (by simp) i).trans_le (hm i n x)

lemma T_stencil {ε : ℝ} (he : 0 < ε) :
    ∃ d, ∀ n, ∃ D : Output n →ₗ[ℝ] Output n, stencil d D ∧
      ∀ x, Deep d x → ∀ i, ‖row (p.A n).T (x,i)-row D (x,i)‖ ≤ ε := by
  obtain ⟨d,hd⟩ := p.proj_stencil he
  refine ⟨d+5,fun n => ?_⟩
  obtain ⟨D,hD,hε⟩ := hd n
  refine ⟨D-(p.A n).localCov,?_,?_⟩
  · intro x y hx hy X Y h i
    have hh {m} (hm : m ≤ d+5) : Agree m x y X Y := fun z hz => h z (hz.trans hm)
    simp only [LinearMap.sub_apply,PiLp.sub_apply,hD x y (hx.mono (by omega)) (hy.mono (by omega))
      X Y (hh (by omega)) i,(p.cov_stencil n) x y (hx.mono (by omega)) (hy.mono (by omega))
      X Y (hh (by omega)) i]
  intro x hx i
  have ht : row (p.A n).T (x,i)-row (D-(p.A n).localCov) (x,i) =
      row (p.A n).proj (x,i)-row D (x,i) := by
    apply ext_inner_right ℝ
    intro v
    simp only [inner_sub_left,row_eq,Frame.T,LinearMap.sub_apply,PiLp.sub_apply]; ring
  rw [ht]
  exact hε _ (hx.mono (by omega)) _

end Parameters
end Melting.Fine.Scalar

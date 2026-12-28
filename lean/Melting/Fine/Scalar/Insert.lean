import Melting.Fine.Scalar.Drift

/-! Moving a smaller Dirichlet box into the interior preserves the
energy norm. The polar form of the diagonal reference restricts exactly. -/
noncomputable section
open Orientation Real Finset Melting.Upper.Block
open Melting.Upper (grid_le grid_self grid_triangle grid_symm square mem_square)
open scoped RealInnerProductSpace
namespace Melting.Fine.Scalar
local notation "ρ" => Melting.Upper.grid

variable {m n : ℕ} {x : ↥(pad n)} {w β r : ℝ}
def Fits (m n : ℕ) (t : T) := ∀ z ∈ pad m, z+t ∈ domain n

lemma pad_dist {x y : T} (hx : x ∈ pad m) (hy : y ∈ pad m) : ρ x y ≤ m+1 := by
  simp [pad,box_mem,grid_le,abs_le] at hx hy ⊢
  omega

lemma Deep.fits (hx : Deep (m+1) x) (z : ↥(pad m)) : Fits m n (x.val-z.val) :=
  fun _ hy => hx.site (by rw [step_grid]; exact pad_dist z.prop hy)

lemma Fits.edge {t : T} (h : Fits m n t) {e : Edge} (he : e ∈ edges (domain m)) :
    front t e ∈ edges (domain n) := by
  rw [edge_mem_iff,tr_tail,tr_head]
  exact ((edge_mem_iff _ _).mp he).imp (fun he => h _ (domain_pad _ he))
    (fun he => h _ (domain_pad _ he))

def place (n : ℕ) (t : T) (X : Output m) : Output n :=
  WithLp.toLp 2 fun i => fill m X (i.1.val-t) i.2
def placeB (n : ℕ) (t : T) (v : Bonds m) : Bonds n :=
  fun e => extendB (domain m) v (back t e)
def trim (m : ℕ) (t : T) (v : Bonds n) : Bonds m :=
  fun e => extendB (domain n) v (front t e)

lemma norm_place {t : T} (h : Fits m n t) (X : Output m) : ‖place n t X‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  let f : Index m → Index n := fun i => (⟨i.1.val+t,domain_pad _ (h _ i.1.prop)⟩,i.2)
  have hi : Function.Injective f := by
    intro i j he
    exact Prod.ext (Subtype.ext (add_right_cancel
      (show i.1.val+t = j.1.val+t from congrArg (fun a : Index n => a.1.val) he)))
      (congrArg (fun k : Index n => k.2) he)
  rw [← sum_subset (subset_univ (univ.image f)) (f := fun i => place n t X i ^ 2)
    (by
      intro i _ hn
      have hs : i.1.val-t ∉ pad m := fun he => hn (mem_image.mpr
        ⟨(⟨_,he⟩,i.2),mem_univ _,by simp [f]⟩)
      simp [place,fill,hs]),sum_image hi.injOn]
  apply sum_congr rfl
  intro i _
  simp [place,f,fill,i.1.prop]

lemma placeK {t : T} (h : Fits m n t) (v : Bonds m) :
    energyMap n w β (placeB n t v) = place n t (energyMap m w β v) := by
  have he : extendB (domain n) (placeB n t v) = slide (-t) (extendB (domain m) v) := by
    funext e
    by_cases hh : e ∈ edges (domain n)
    · simp [extendB_apply,hh,placeB,slide,back,sub_eq_add_neg]
    · have hh' : back t e ∉ edges (domain m) := fun ha => hh (by simpa using h.edge ha)
      rw [inactive _ _ hh]
      change _ = extendB _ v (e.1+ -t,e.2)
      rw [← sub_eq_add_neg]
      exact (inactive v (back t e) hh').symm
  ext i
  change out _ _ _ _ _ = fill m _ _ _
  rw [he,fill_energy,slide_energy,sub_eq_add_neg]

lemma out_congr {v u : Edge → V} {x : T}
    (h : ∀ y, ρ x y ≤ 1 → ∀ j, v (y,j) = u (y,j)) :
    out w β v x = out w β u x := by
  have h₀ := h x (by simp)
  have h₁ := h (x+a) (by simp [grid_le,a])
  have h₂ := h (x+b) (by simp [grid_le,b])
  funext i; cases i <;> simp [out,curl,P,h₀,h₁,h₂]

lemma trimK {t : T} {z : ↥(pad m)} (hz : Deep 2 z) (v : Bonds n) (x : ↥(pad n))
    (hx : x.val = z.val+t) (i : Channel) :
    energyMap m w β (trim m t v) (z,i) = energyMap n w β v (x,i) := by
  change out w β _ z i = out w β _ x i
  rw [hx,← slide_energy]
  apply congrFun (out_congr _)
  intro y hy j
  have hm : (y,j) ∈ edges (domain m) := (edge_mem_iff _ _).mpr (.inl
    (hz.site ((grid_triangle _ y _).trans (Nat.add_le_add hy (tail_grid (y,j))))))
  rw [extendB_apply,dite_eq_left hm]; rfl

def pairing (x y : V) := dot (Strain.coords x) (Strain.coords y)
lemma diag_polar (v u : Bonds m) :
    (diag _ r).polarBilin v u = 2*(π*r)*∑ i, pairing (v i) (u i) := by
  rw [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar,diag_eval,diag_eval,diag_eval,
    mul_sum,mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp [pairing,Strain.size,dot]; ring

lemma diag_move {t : T} (h : Fits m n t) (v : Bonds m) (u : Bonds n) :
    (diag _ r).polarBilin (placeB n t v) u = (diag _ r).polarBilin v (trim m t u) := by
  rw [diag_polar,diag_polar]
  apply congrArg (2*(π*r) * ·)
  let f : ↥(edges (domain m)) → ↥(edges (domain n)) := fun e => ⟨front t e,h.edge e.prop⟩
  have hi : Function.Injective f := fun i j he =>
    Subtype.ext ((trE t).injective (congrArg Subtype.val he))
  rw [← sum_subset (subset_univ (univ.image f)) (f := fun i => pairing (placeB n t v i) (u i))
    (by
      intro i _ hn
      have hs : back t i ∉ edges (domain m) := fun he => hn (mem_image.mpr
        ⟨⟨_,he⟩,mem_univ _,by simp [f]⟩)
      simp [pairing,placeB,inactive v _ hs,dot]),sum_image hi.injOn]
  apply sum_congr rfl
  intro i _
  simp [placeB,trim,f,extendB_apply,i.prop,h.edge i.prop]

namespace Parameters
variable (p : Parameters w β r)
lemma cov_move {t : T} (h : Fits m n t) {z : ↥(pad m)} (hz : Deep 2 z)
    (x : ↥(pad n)) (hx : x.val = z.val+t) (i : Channel) :
    (p.A n).localCov (unit n (x,i)) =
      place n t ((p.A m).localCov (unit m (z,i))) := by
  let b := (p.A m).pull (unit m (z,i))
  have he : inverse (p.A n).pos' ((p.A n).pull (unit n (x,i))) =
      placeB n t (inverse (p.A m).pos' b) := by
    apply inverse_unique
    intro v
    rw [diag_move h,inverse_eq]
    simp only [b,Frame.pull_apply,real_inner_comm _ (unit _ _),unit_inner]
    exact trimK (w := w) (β := β) hz v x hx i
  rw [Frame.local_eq,he,Frame.local_eq]
  exact placeK h _

lemma norm_proj (u : Output n) : ‖(p.A n).proj u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Frame.proj_self]; exact (p.A n).proj_bound _

lemma proj_move {t : T} (h : Fits m n t) (z : ↥(pad m))
    (x : ↥(pad n)) (hx : x.val = z.val+t) (i : Channel) :
    ‖(p.A n).proj (unit n (x,i)) - place n t ((p.A m).proj (unit m (z,i)))‖^2 =
    ‖(p.A n).proj (unit n (x,i))‖^2 - ‖(p.A m).proj (unit m (z,i))‖^2 := by
  let Y := (p.A m).proj (unit m (z,i))
  obtain ⟨v,hv⟩ := (p.A m).image_proj (unit m (z,i))
  have he : (p.A n).K (placeB n t v) = place n t Y :=
    (placeK h v).trans (congrArg (place n t) hv)
  have hh : ⟪(p.A n).proj (unit n (x,i)),place n t Y⟫ = ‖Y‖^2 := by
    rw [← he,Frame.proj_orth,he,real_inner_comm,unit_inner]
    change fill m Y (x.val-t) i = _
    rw [hx,add_sub_cancel_right,filled,← unit_inner,real_inner_comm]
    exact (p.A m).proj_self _
  rw [norm_sub_sq_real,norm_place h,hh]
  unfold Y; ring

end Parameters
end Melting.Fine.Scalar

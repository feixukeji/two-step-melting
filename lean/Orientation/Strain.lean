import Orientation.Waves
import Orientation.Green
import Orientation.Airy

/-! Constant strains: an explicit dual potential on all face centers. -/
noncomputable section
open Real
namespace Orientation

lemma sq_dot_le (x y : V) : dot x y ^ 2 ≤ sq x * sq y := by
  unfold sq dot
  linarith only [sq_nonneg (x.1*y.2-x.2*y.1)]

lemma sym_nonneg (F : Strain) : 0 ≤ symSq F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma strain_sq (F : Strain) (e : Edge) : strain F e ^ 2 ≤ symSq F := by
  let v := dir e
  let r := (F 0 1 + F 1 0)/2
  let p : V := (F 0 0,r)
  let q' : V := (r,F 1 1)
  have he : strain F e = dot v (dot p v,dot q' v) := by
    simp [strain,dot,p,q',v,r]
    ring
  have he' : sq p + sq q' = symSq F := by
    simp [symSq,sq,dot,p,q',r,Fin.sum_univ_two]
    ring
  rw [he]
  apply (sq_dot_le _ _).trans
  have hv : sq v = 1 := dir_sq _
  rw [hv,one_mul,← he']
  have hp := sq_dot_le p v
  have hq := sq_dot_le q' v
  rw [hv,mul_one] at hp hq
  simp only [sq,dot] at hp hq ⊢
  linarith

def load (F : Strain) (e : Edge) := strain F e • dir e

lemma load_sq (F : Strain) (e : Edge) : sq (load F e) ≤ symSq F := by
  have he : sq (load F e) = strain F e ^ 2 * sq (dir e) := by simp [load,sq,dot]; ring
  rw [he,dir_sq,mul_one]
  exact strain_sq _ _

def height (f : Face) : ℤ := if f.2 then 1 else 0

def plane (A B C : V) (f : Face) : V :=
  (f.1.2:ℝ) • A - (f.1.1:ℝ) • B +
    ((height f:ℝ) - f.1.1 - f.1.2) • C

def strainField (F : Strain) :=
  plane (load F (0,0)) (load F (0,1)) (load F (0,2))

theorem strain_dual (F : Strain) (e : Edge) :
    dual (strainField F) e = load F e := by
  obtain ⟨x,i⟩ := e
  fin_cases i <;> ext <;>
    simp [dual,strainField,plane,height,a,b,load,strain] <;> ring

private lemma third_coord (m z : ℤ) (hz : -1 ≤ z ∧ z ≤ 1) :
    (m:ℝ)^2 ≤ (3*(m:ℝ)-z)^2 ∧ (z:ℝ)^2 ≤ (3*(m:ℝ)-z)^2 := by
  have hm : |m| ≤ |3*m-z| := by simp only [abs_eq_max_neg]; omega
  have h : |z| ≤ |3*m-z| := by simp only [abs_eq_max_neg]; omega
  constructor <;> apply sq_le_sq.mpr
  · exact_mod_cast hm
  · exact_mod_cast h

private lemma center_sq (f g : Face) :
    let z := height f - height g
    let m := f.1.1 - g.1.1
    let n := f.1.2 - g.1.2
    ((3:ℝ)*m-z)^2 + ((3:ℝ)*n-z)^2 ≤ 18 * sq (center f - center g) := by
  let t : T := (3*(f.1.1-g.1.1)-(height f-height g),3*(f.1.2-g.1.2)-(height f-height g))
  have he : lat t = (3:ℝ) • (center f - center g) := by
    obtain ⟨x,i⟩ := f
    obtain ⟨y,j⟩ := g
    cases i <;> cases j <;> ext <;> simp [t,center,height,a,b,lat,cart] <;> ring
  have hh : sq (lat t) = 9 * sq (center f - center g) := by
    rw [he]; simp [sq,dot]; ring
  rw [lattice_square] at hh
  have hl : (t.1:ℝ)^2 + (t.2:ℝ)^2 ≤ 18 * sq (center f - center g) := by
    linarith [sq_nonneg ((t.1:ℝ)+(t.2:ℝ))]
  simpa [t] using hl

private lemma triple (r s t : ℝ) : (r-s+t)^2 ≤ 3*(r^2+s^2+t^2) := by
  linarith [sq_nonneg (r+s),sq_nonneg (r-t),sq_nonneg (s+t)]

private lemma plane_ineq (A B C : V) (m n z : ℝ) :
    sq (n • A - m • B + (z-m-n) • C) ≤
      3 * (n^2 * sq A + m^2 * sq B + (z-m-n)^2 * sq C) := by
  simp [sq,dot]
  linarith only [triple (n*A.1) (m*B.1) ((z-m-n)*C.1),
    triple (n*A.2) (m*B.2) ((z-m-n)*C.2)]

theorem strain_lipschitz (F : Strain) (f g : Face) :
    sq (strainField F f - strainField F g) ≤ 378 * symSq F * sq (center f - center g) := by
  let m := f.1.1 - g.1.1
  let n := f.1.2 - g.1.2
  let z := height f - height g
  have hz : -1 ≤ z ∧ z ≤ 1 := by unfold z height; split_ifs <;> norm_num
  have ht : (n:ℝ)^2 + (m:ℝ)^2 + ((z:ℝ)-m-n)^2 ≤ 126 * sq (center f - center g) := by
    have h := center_sq f g
    change ((3:ℝ)*m-z)^2 + ((3:ℝ)*n-z)^2 ≤ _ at h
    have hs := triple (z:ℝ) (m:ℝ) (-(n:ℝ))
    obtain ⟨hn,hz'⟩ := third_coord n z hz
    obtain ⟨hm,_⟩ := third_coord m z hz
    linarith [sq_nonneg (3*(m:ℝ)-z)]
  let A := load F (0,0)
  let B := load F (0,1)
  let C := load F (0,2)
  have he : strainField F f - strainField F g =
      (n:ℝ) • A - (m:ℝ) • B + ((z:ℝ)-m-n) • C := by
    change plane A B C f - plane A B C g = _
    ext <;> simp [plane,m,n,z] <;> ring
  rw [he]
  apply (plane_ineq _ _ _ _ _ _).trans
  have ha : sq A ≤ symSq F := load_sq _ _
  have hb : sq B ≤ symSq F := load_sq _ _
  have hc : sq C ≤ symSq F := load_sq _ _
  linarith only [mul_le_mul_of_nonneg_right ht (sym_nonneg F),
    mul_le_mul_of_nonneg_left ha (sq_nonneg (n:ℝ)),mul_le_mul_of_nonneg_left hb (sq_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_left hc (sq_nonneg ((z:ℝ)-m-n))]

def strainWork (Λ : Region) (F : Strain) (s : State) :=
  ∑ e ∈ edges Λ, strain F e * P (B s) e

lemma strain_pair (Λ : Region) (F : Strain) (p : Sample Λ) :
    faceTest (faces Λ) (strainField F) (fill Λ 0 p) = -strainWork Λ F (fill Λ 0 p) := by
  rw [charge_adjoint]
  unfold strainWork
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [strain_dual]
  simp [load,dot,P]
  ring

theorem strain_variance {Λ : Region} {w : Core} {β r : ℝ}
    (hr : 0 ≤ r) (hl : LipVariance Λ (gibbs Λ w β) r) (F : Strain) :
    gibbs Λ w β (fun s => strainWork Λ F s ^ 2) ≤ 2268 * r * Λ.card * symSq F := by
  have hv := hl (strainField F) (378*symSq F) (mul_nonneg (by norm_num) (sym_nonneg _))
    (fun f _ g _ => strain_lipschitz F f g)
  have hf : ((faces Λ).card:ℝ) ≤ 6*Λ.card := by exact_mod_cast card_faces_le Λ
  apply le_trans _ (hv.trans (b := r * (faces Λ).card * (378 * symSq F)) ?_)
  · apply le_of_eq
    apply gibbs_congr
    intro p
    rw [strain_pair,neg_sq]
  · linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hr) (sym_nonneg F)]

end Orientation

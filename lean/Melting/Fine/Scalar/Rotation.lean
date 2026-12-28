import Melting.Fine.Scalar.Limit

/-! Rotation through two thirds of π. Each up triangle is sent to
an up triangle, with the three bond labels cyclically permuted. -/
noncomputable section
open Orientation Real Finset
namespace Melting.Fine.Scalar

def turn : T ≃ T where
  toFun x := (-x.1-x.2,x.1)
  invFun x := (x.2,-x.1-x.2)
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp; ring

def R : V →ₗ[ℝ] V where
  toFun z := (-z.1/2 - √3*z.2/2,√3*z.1/2-z.2/2)
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring

lemma turn_add (x y : T) : turn (x+y) = turn x + turn y := by
  ext <;> simp [turn]; ring

lemma turn_a (x : T) : turn (x+a) = turn x + b - a := by
  rw [turn_add,show turn a = b-a by decide]; abel
lemma turn_b (x : T) : turn (x+b) = turn x - a := by
  rw [turn_add,show turn b = -a by decide,sub_eq_add_neg]

lemma R_lat (x : T) : R (lat x) = lat (turn x) := by
  ext <;> simp [turn,lat,cart,R]
  · linear_combination -(x.2:ℝ)/4 * sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  · ring

lemma R_dot (x y : V) : dot (R x) (R y) = dot x y := by
  simp [R,dot]
  linear_combination ((x.1*y.1 + x.2*y.2)/4) * sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

lemma R_period (x : V) : R (R (R x)) = x := by
  have h : R (R x) = -x - R x := by
    ext <;> simp [R]
    · linear_combination -x.1/4 * sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    · linear_combination -x.2/4 * sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [h,map_sub,map_neg,h]; abel

lemma R_ne {x : V} (hx : x ≠ 0) : R x ≠ 0 := by
  intro h; exact hx (by rw [← R_period x,h,map_zero,map_zero])

lemma direction_R (k : V) : direction (R k) = R (direction k) := by
  rw [direction,direction,map_smul,length,length,Orientation.sq,R_dot]; rfl

def perm : Fin 3 ≃ Fin 3 where
  toFun i := i+2
  invFun i := i+1
  left_inv := by decide
  right_inv := by decide

def turnE : Edge ≃ Edge where
  toFun e := (turn e.1 - a,perm e.2)
  invFun e := (turn.symm (e.1 + a),perm.symm e.2)
  left_inv := by intro e; simp
  right_inv := by intro e; simp

def shiftF (j : Bool) := if j then a else a+a

def turnF : Face ≃ Face where
  toFun f := (turn f.1 - shiftF f.2,f.2)
  invFun f := (turn.symm (f.1 + shiftF f.2),f.2)
  left_inv := by intro f; simp
  right_inv := by intro f; simp

lemma R_center (f : Face) : center (turnF f) = R (center f) := by
  obtain ⟨x,j⟩ := f
  simp only [center,map_add,map_smul,R_lat,turnF,Equiv.coe_fn_mk,lat_sub,lat_add,
    show turn a = b-a by decide,show turn b = -a by decide,
    show lat (-a) = -lat a by simpa using lat_sub 0 a]
  cases j <;> simp [shiftF,lat_add] <;> ext <;> simp <;> ring

lemma mem_back (Λ : Region) (x : T) :
    x ∈ Λ.image turn.symm ↔ turn x ∈ Λ := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    simpa
  · exact fun h => mem_image.mpr ⟨_,h,turn.symm_apply_apply _⟩

lemma mem_E (Λ : Region) (e : Edge) :
    turnE e ∈ edges Λ ↔ e ∈ edges (Λ.image turn.symm) := by
  obtain ⟨x,i⟩ := e
  rw [edge_mem_iff,edge_mem_iff,mem_back,mem_back]
  fin_cases i <;> norm_num [turnE,perm,tail,head,turn_a,turn_b,sub_add_eq_add_sub,or_comm]

lemma mem_F (Λ : Region) (f : Face) :
    turnF f ∈ faces Λ ↔ f ∈ faces (Λ.image turn.symm) := by
  obtain ⟨x,j⟩ := f
  cases j
  · change (turn x - (a+a),false) ∈ faces Λ ↔ _
    have h : turn x - (a+a)+b+a = turn x+b-a := by abel
    have h' : turn x - (a+a)+a = turn x-a := by abel
    have h'' : turn x-a+b-a = turn x-(a+a)+b := by abel
    simp only [face_down,mem_back,turn_a,turn_b,h,h',h'']
    tauto
  · change (turn x - a,true) ∈ faces Λ ↔ _
    simp only [face_up,mem_back,turn_a,turn_b,sub_add_cancel,sub_add_eq_add_sub]
    tauto

def rotated (X : Edge → V) (e : Edge) :=
  let f := turnE.symm e
  if f.2 = 0 then R (X f) else -R (X f)

lemma rotated_edge (X : Edge → V) (e : Edge) :
    rotated X (turnE e) = if e.2 = 0 then R (X e) else -R (X e) := by simp [rotated]

lemma rotated_sub (X Y : Edge → V) : rotated (X-Y) = rotated X - rotated Y := by
  funext e; simp only [rotated,Pi.sub_apply,map_sub]; split <;> abel

lemma rotated_dir (e : Edge) :
    dir (turnE e) = if e.2 = 0 then R (dir e) else -R (dir e) := by
  obtain ⟨x,i⟩ := e
  fin_cases i <;> norm_num [turnE,perm,dir₀,dir₁,dir₂,R] <;>
    norm_num [div_eq_mul_inv,← mul_assoc]
  ring

lemma rotated_P (X : Edge → V) (e : Edge) :
    P (rotated X) (turnE e) = P X e := by
  have hn (u v : V) : dot (-u) (-v) = dot u v := by simp [dot]
  rw [P,rotated_dir,rotated_edge,P]
  split <;> simp only [hn,R_dot]

lemma rotated_curl (X : Edge → V) (f : Face) :
    curl (rotated X) (turnF f) = R (curl X f) := by
  have h₀ (x) : rotated X (turn x-a,2) = R (X (x,0)) := rotated_edge X (x,0)
  have h₁ (x) : rotated X (turn x-a,0) = -R (X (x,1)) := rotated_edge X (x,1)
  have h₂ (x) : rotated X (turn x-a,1) = -R (X (x,2)) := rotated_edge X (x,2)
  obtain ⟨x,j⟩ := f
  cases j
  · have ha : turn x-(a+a)+a = turn x-a := by abel
    have hb : turn x-(a+a)+b = turn (x+a)-a := by rw [turn_a]; abel
    have hc : turn x-(a+a) = turn (x+b)-a := by rw [turn_b]; abel
    change curl (rotated X) (turn x-(a+a),false) = _
    simp only [curl,Bool.false_eq_true,↓reduceIte,ha,hb,h₁,h₂,map_sub]
    rw [hc,h₀]
    abel
  · change curl (rotated X) (turn x-a,true) = _
    simp only [curl,↓reduceIte,h₀,h₁,h₂,map_add,map_sub]
    abel

end Melting.Fine.Scalar

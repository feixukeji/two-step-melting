import Melting.Model
import Orientation.Stokes

noncomputable section
open Orientation Real
namespace Melting
variable (X : Edge → V) (s : Edge → ℝ)

lemma localQ_center (f : Face) : localQ X s f =
    -curl (fun e => X e + s e • (lat (R (head e)) - lat (R (base f)))) f := by
  unfold localQ curl
  split <;> ext <;> simp <;> ring

lemma localQ_up (x : T) : localQ X s (x,true) =
    -X (x,0) + X (x,1) - X (x,2) - s (x,0) • ((0,√3) : V) +
    (s (x,1)-s (x,2)) • ((-3/2,√3/2) : V) := by
  have h (z : T) : lat (R (x+z)) - lat (R x) = lat (R z) := by
    rw [← lat_sub,show R (x+z) - R x = R z by ext <;> simp [R] <;> ring]
  have ha : lat (R a) = (0,√3) := by ext <;> norm_num [R,lat,cart,a] <;> ring
  have hb : lat (R b) = (-3/2,√3/2) := by ext <;> norm_num [R,lat,cart,b] <;> ring
  rw [localQ_center]
  simp [curl,base,head,h,ha,hb,sub_smul]
  ext <;> simp <;> ring

lemma localQ_down (x : T) : localQ X s (x,false) =
    X (x+b,0) - X (x+a,1) + X (x,2) +
    (s (x+b,0)-s (x+a,1)) • ((0,√3) : V) := by
  have h : lat (R (x+b+a)) - lat (R (x+b)) = (0,√3) := by
    rw [← lat_sub,show R (x+b+a) - R (x+b) = R a by ext <;> simp [R] <;> ring]
    ext <;> norm_num [R,lat,cart,a] <;> ring
  rw [localQ_center]
  simp [curl,base,head,add_right_comm x a b,h,sub_smul]
  ext <;> simp <;> ring

def faceCost (f : Face) :=
  incidence (fun e => P X e ^ 2) (fun e => -(P X e ^ 2)) f +
    Orientation.sq (localQ X s f) + curl s f ^ 2

lemma faceCost_nonneg (f : Face) : 0 ≤ faceCost X s f := by
  apply add_nonneg _ (sq_nonneg _)
  apply add_nonneg _ (sq_nonneg' _)
  unfold incidence
  split <;> simp only [sub_neg_eq_add] <;> positivity

private lemma six_squares (a b c d e f : ℝ) :
    (a+b+c+d+e+f)^2 ≤ 6*(a^2+b^2+c^2+d^2+e^2+f^2) := by
  linarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (a-e),
    sq_nonneg (a-f),sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (b-e),sq_nonneg (b-f),
    sq_nonneg (c-d),sq_nonneg (c-e),sq_nonneg (c-f),sq_nonneg (d-e),sq_nonneg (d-f),
    sq_nonneg (e-f)]

private lemma triangle_bound (t a b c d e f A B C D E F : ℝ)
    (h : √3*t = A*a+B*b+C*c+D*d+E*e+F*f)
    (ha : A^2 ≤ 9) (hb : B^2 ≤ 9) (hc : C^2 ≤ 9)
    (hd : D^2 ≤ 9) (he : E^2 ≤ 9) (hf : F^2 ≤ 9) :
    t^2 ≤ 18*(a^2+b^2+c^2+d^2+e^2+f^2) := by
  have hh := six_squares (A*a) (B*b) (C*c) (D*d) (E*e) (F*f)
  rw [← h,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hh
  simp only [mul_pow] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right ha (sq_nonneg a),
    mul_le_mul_of_nonneg_right hb (sq_nonneg b),mul_le_mul_of_nonneg_right hc (sq_nonneg c),
    mul_le_mul_of_nonneg_right hd (sq_nonneg d),mul_le_mul_of_nonneg_right he (sq_nonneg e),
    mul_le_mul_of_nonneg_right hf (sq_nonneg f)]

lemma corner0 (x : T) :
    (endpoint X s (x,0) x - endpoint X s (x,1) x)^2 ≤
      18 * faceCost X s (x,true) := by
  have ht := triangle_bound (endpoint X s (x,0) x - endpoint X s (x,1) x)
    (P X (x,0)) (P X (x,1)) (P X (x,2)) (localQ X s (x,true)).1
    (localQ X s (x,true)).2 (curl s (x,true)) 1 1 (-2) 1 (-√3) (-3) (by
      have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
      simp only [endpoint,P,localQ_up,dir₀,dir₁,dir₂,dot,J,curl]
      norm_num [head,add_right_comm x a b,show a ≠ b by decide,show b ≠ a by decide,
        show a ≠ 0 by decide,show b ≠ 0 by decide]
      linear_combination (-s (x,0)+s (x,1)/2-s (x,2)/2+(X (x,1)).1/2) * hr)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Real.sq_sqrt]) (by norm_num)
  apply ht.trans_eq
  simp [faceCost,incidence,Orientation.sq,dot]; ring

lemma corner1 (x : T) :
    (endpoint X s (x,0) (x+a) - endpoint X s (x,2) (x+a))^2 ≤
      18 * faceCost X s (x,true) := by
  have ht := triangle_bound (endpoint X s (x,0) (x+a) - endpoint X s (x,2) (x+a))
    (P X (x,0)) (P X (x,1)) (P X (x,2)) (localQ X s (x,true)).1
    (localQ X s (x,true)).2 (curl s (x,true)) (-1) 2 (-1) (-1) (-√3) 0 (by
      have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
      simp only [endpoint,P,localQ_up,dir₀,dir₁,dir₂,dot,J,curl]
      norm_num [head,add_right_comm x a b,show a ≠ b by decide,show b ≠ a by decide,
        show a ≠ 0 by decide,show b ≠ 0 by decide]
      linear_combination (s (x,1)/2-s (x,2)/2+(X (x,2)).1/2) * hr)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Real.sq_sqrt]) (by norm_num)
  apply ht.trans_eq
  simp [faceCost,incidence,Orientation.sq,dot]; ring

lemma corner2 (x : T) :
    (endpoint X s (x,1) (x+b) - endpoint X s (x,2) (x+b))^2 ≤
      18 * faceCost X s (x,true) := by
  have ht := triangle_bound (endpoint X s (x,1) (x+b) - endpoint X s (x,2) (x+b))
    (P X (x,0)) (P X (x,1)) (P X (x,2)) (localQ X s (x,true)).1
    (localQ X s (x,true)).2 (curl s (x,true)) (-2) 1 1 (-2) 0 0 (by
      have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
      simp only [endpoint,P,localQ_up,dir₀,dir₁,dir₂,dot,J,curl]
      norm_num [head,add_right_comm x a b,show a ≠ b by decide,show b ≠ a by decide,
        show a ≠ 0 by decide,show b ≠ 0 by decide]
      linear_combination (s (x,1)-s (x,2)-(X (x,1)).1/2+(X (x,2)).1/2) * hr)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply ht.trans_eq
  simp [faceCost,incidence,Orientation.sq,dot]; ring

lemma corner3 (x : T) :
    (endpoint X s (x+b,0) (x+b) - endpoint X s (x,2) (x+b))^2 ≤
      18 * faceCost X s (x,false) := by
  have ht := triangle_bound (endpoint X s (x+b,0) (x+b) - endpoint X s (x,2) (x+b))
    (P X (x+b,0)) (P X (x+a,1)) (P X (x,2)) (localQ X s (x,false)).1
    (localQ X s (x,false)).2 (curl s (x,false)) (-1) 2 (-1) 1 (√3) 3 (by
      have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
      simp only [endpoint,P,localQ_down,dir₀,dir₁,dir₂,dot,J,curl]
      norm_num [head,add_right_comm x a b,show a ≠ b by decide,show b ≠ a by decide,
        show a ≠ 0 by decide,show b ≠ 0 by decide]
      linear_combination (-s (x+b,0)+s (x+a,1)-s (x,2)+(X (x,2)).1/2) * hr)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Real.sq_sqrt]) (by norm_num)
  apply ht.trans_eq
  simp [faceCost,incidence,Orientation.sq,dot]; ring

lemma corner4 (x : T) :
    (endpoint X s (x+b,0) (x+b+a) - endpoint X s (x+a,1) (x+b+a))^2 ≤
      18 * faceCost X s (x,false) := by
  have ht := triangle_bound (endpoint X s (x+b,0) (x+b+a) - endpoint X s (x+a,1) (x+b+a))
    (P X (x+b,0)) (P X (x+a,1)) (P X (x,2)) (localQ X s (x,false)).1
    (localQ X s (x,false)).2 (curl s (x,false)) 1 1 (-2) (-1) (√3) 0 (by
      have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
      simp only [endpoint,P,localQ_down,dir₀,dir₁,dir₂,dot,J,curl]
      norm_num [head,add_right_comm x a b,show a ≠ b by decide,show b ≠ a by decide,
        show a ≠ 0 by decide,show b ≠ 0 by decide]
      linear_combination ((X (x+a,1)).1/2) * hr)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Real.sq_sqrt]) (by norm_num)
  apply ht.trans_eq
  simp [faceCost,incidence,Orientation.sq,dot]; ring

lemma corner5 (x : T) :
    (endpoint X s (x+a,1) (x+a) - endpoint X s (x,2) (x+a))^2 ≤
      18 * faceCost X s (x,false) := by
  have ht := triangle_bound (endpoint X s (x+a,1) (x+a) - endpoint X s (x,2) (x+a))
    (P X (x+b,0)) (P X (x+a,1)) (P X (x,2)) (localQ X s (x,false)).1
    (localQ X s (x,false)).2 (curl s (x,false)) (-2) 1 1 2 0 0 (by
      have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
      simp only [endpoint,P,localQ_down,dir₀,dir₁,dir₂,dot,J,curl]
      norm_num [head,add_right_comm x a b,show a ≠ b by decide,show b ≠ a by decide,
        show a ≠ 0 by decide,show b ≠ 0 by decide]
      linear_combination (-(X (x+a,1)).1/2+(X (x,2)).1/2) * hr)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply ht.trans_eq
  simp [faceCost,incidence,Orientation.sq,dot]; ring

end Melting

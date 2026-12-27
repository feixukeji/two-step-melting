import Melting.Section
import Orientation.Stokes
import Orientation.Order

noncomputable section
open Orientation Real Function
namespace Melting

lemma R_sub (x y : T) : R (x-y) = R x - R y := by ext <;> simp [R] <;> ring

lemma B_gaugeM (m : T → T) (z : Config) : B (gaugeM m z).1 = B z.1 := by
  have h (x) : u (gaugeM m z).1 x = u z.1 x + lat (m x) := by
    ext <;> simp [gaugeM,u,lat,cart] <;> ring
  funext e
  unfold B d
  rw [h,h]
  simp only [gaugeM,lat_add,lat_sub]
  abel

def liftX (n : T → ℝ) (X : Edge → V) (e : Edge) :=
  X e + n (tail e) • lat (R (head e - tail e))
def liftS (n : T → ℝ) (s : Edge → ℝ) (e : Edge) :=
  s e + (n (head e) - n (tail e))

lemma real_gaugeN (n : T → ℤ) (z : Config) :
    B (gaugeN n z).1 = liftX (fun x => n x) (B z.1) ∧
    (fun e => ((gaugeN n z).2 e : ℝ)) = liftS (fun x => n x) (fun e => z.2 e) := by
  constructor
  · funext e
    simp only [B, liftX,gaugeN,d,u,lat_sub,lat_zsmul]
    abel
  · funext e; simp [gaugeN,liftS]

variable (n : T → ℝ) (X : Edge → V) (s : Edge → ℝ)

lemma lift_P : P (liftX n X) = P X := by
  funext e
  simp only [P,liftX,lat_R,dir]
  simp [dot,J]; ring

lemma lift_c : curl (liftS n s) = curl s := by
  funext f
  cases f with | mk x k =>
    cases k <;> simp [curl,liftS,head,tail,add_right_comm x a b] <;> ring

lemma lift_Q : localQ (liftX n X) (liftS n s) = localQ X s := by
  let v := fun x => n x • lat (R x)
  have hl (e : Edge) : liftX n X e + liftS n s e • lat (R (head e)) =
      X e + s e • lat (R (head e)) + d v e := by
    simp only [liftX,liftS,d,v,R_sub,lat_sub,smul_sub,add_smul,sub_smul]
    abel
  funext f
  unfold localQ
  simp_rw [hl,lift_c]
  have h (Y : Edge → V) : curl (fun e => Y e + d v e) f = curl Y f := by
    suffices curl (fun e => Y e + d v e) f = curl Y f + curl (d v) f by simpa
    unfold curl; split <;> ext <;> simp <;> ring
  rw [h]

lemma lift_action (Λ : Region) (w E : ℝ) :
    action Λ w E (liftX n X) (liftS n s) = action Λ w E X s := by
  rw [action,lift_P,lift_c,lift_Q]; rfl

lemma gauge_energy (Λ : Region) (w E : ℝ) (m : T → T) (k : T → ℤ) (z : Config) :
    energy Λ w E (gaugeM m (gaugeN k z)) = energy Λ w E z := by
  unfold energy
  rw [B_gaugeM]
  change action _ _ _ (B (gaugeN k z).1) (fun e => ((gaugeN k z).2 e : ℝ)) = _
  rw [(real_gaugeN k z).1,(real_gaugeN k z).2,lift_action]

lemma star_end (x : T) (e : Edge) :
    e ∈ starEdges x ↔ x = tail e ∨ x = head e := by
  simpa [edges,eq_comm] using edge_mem_iff {x} e

lemma star_size (x : T) : (starEdges x).card = 6 := by
  rcases x with ⟨i,j⟩
  unfold starEdges
  repeat' rw [Finset.card_insert_of_notMem] 
  all_goals norm_num [a,b] <;> omega

lemma lift_endpoint (e : Edge) (x : T) (h : e ∈ starEdges x) :
    endpoint (liftX n X) (liftS n s) e x = endpoint X s e x + √3 * n x := by
  have hJ := dir_unit e
  have ht : dot (J (dir e)) (liftX n X e) =
      dot (J (dir e)) (X e) + √3 * n (tail e) := by
    rw [liftX,lat_R,← dir]
    simp [Orientation.sq,dot] at hJ ⊢
    linear_combination √3 * n (tail e) * hJ
  rw [endpoint,ht,endpoint,liftS]
  split
  next hx => rw [hx]; ring
  next hx => rw [((star_end x e).mp h).resolve_right hx]; ring

lemma lift_angle (x : T) :
    angle (liftX n X) (liftS n s) x = angle X s x + √3 * n x := by
  unfold angle
  rw [Finset.sum_congr rfl (fun e he => lift_endpoint n X s e x he),
    Finset.sum_add_distrib,Finset.sum_const,star_size]
  simp; ring

lemma lift_g : g (liftX n X) (liftS n s) = g X s := by
  funext e
  rw [g,lift_angle,lift_angle,liftS,g]; ring

lemma curl_g (f : Face) : curl (g X s) f = -√3 * curl s f := by
  rcases f with ⟨x,k⟩
  cases k <;> simp [curl,g,head,tail,add_right_comm x a b] <;> ring

lemma Ω_gaugeN (k : T → ℤ) (z : Config) (x : T) :
    Ω (gaugeN k z) x = Ω z x + √3 * k x := by
  rw [Ω,(real_gaugeN k z).1,(real_gaugeN k z).2,lift_angle]; rfl

lemma single_gaugeN (k : T → ℤ) (z : Config) (x : T) :
    single x (gaugeN k z) = single x z := by
  have hp : (√3 : ℝ) ≠ 0 := by positivity
  rw [single,Ω_gaugeN,show p * (Ω z x + √3 * k x) = p * Ω z x + k x * (2*π)
    by unfold p; field_simp,cos_add_int_mul_two_pi]; rfl

lemma theta_gaugeN (k : T → ℤ) (z : Config) (x y : T) :
    theta x y (gaugeN k z) = theta x y z := by
  have hp : (√3 : ℝ) ≠ 0 := by positivity
  rw [theta,Ω_gaugeN,Ω_gaugeN,
    show p * (Ω z x + √3 * k x - (Ω z y + √3 * k y)) =
      p * (Ω z x - Ω z y) + ((k x - k y : ℤ) : ℝ) * (2*π)
      by unfold p; push_cast; field_simp; ring,cos_add_int_mul_two_pi]; rfl

lemma neutral (z : Config) (hσ : HasFiniteSupport z.1.2) (hs : HasFiniteSupport z.2) :
    (∑ᶠ f, c z f) = 0 ∧ (∑ᶠ f, burgers z f) = 0 := by
  refine ⟨sum_curl hs,sum_curl (hσ.sub ?_)⟩
  exact hs.subset fun e he hn => he (by simp [hn])

end Melting

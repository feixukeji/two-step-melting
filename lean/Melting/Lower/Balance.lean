import Melting.Lower.Characteristic

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

def atSite (x y : T) : ℝ := if y = x then 1 else 0
def changeX (x : T) := liftX (atSite x) 0
def changeS (x : T) := liftS (atSite x) 0
def work (Λ : Region) (F : Edge → V) (L : Edge → ℝ) (X : Edge → V) (s : Edge → ℝ) :=
  ∑ e ∈ edges Λ, (dot (F e) (X e) + L e * s e)

def Periodic (F : Edge → V) (L : Edge → ℝ) :=
  ∀ x : T, ∃ m : ℤ, work {x} F L (changeX x) (changeS x) = m * (2*π)

lemma work_sub (Λ : Region) (F G : Edge → V) (L M : Edge → ℝ) (X : Edge → V) (s : Edge → ℝ) :
    work Λ (F-G) (L-M) X s = work Λ F L X s - work Λ G M X s := by
  rw [work,work,work,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by simp [dot]; ring

lemma Periodic.sub {F G : Edge → V} {L M : Edge → ℝ} (h : Periodic F L) (g : Periodic G M) :
    Periodic (F-G) (L-M) := by
  intro x
  obtain ⟨m,hm⟩ := h x
  obtain ⟨n,hn⟩ := g x
  exact ⟨m-n,by rw [work_sub,hm,hn,Int.cast_sub,sub_mul]⟩

lemma change_support (x : T) (e : Edge) (he : e ∉ edges {x}) :
    changeX x e = 0 ∧ changeS x e = 0 := by
  simp only [edge_mem_iff,mem_singleton,not_or] at he
  simp [changeX,changeS,liftX,liftS,atSite,he]

def divergenceS (u : Edge → ℝ) (x : T) :=
  u (x-a,0) - u (x,0) + u (x-b,1) - u (x,1) + u (x-b,2) - u (x-a,2)

lemma divergenceS_eq (u : Edge → ℝ) (x : T) :
    divergenceS u x = ∑ e ∈ edges {x}, u e * changeS x e := by
  have hh := divergence (fun e => (u e,0)) x (1,0)
  have hd (e : Edge) : (d (bump x (1,0)) e).1 = changeS x e := by
    simp [changeS,liftS,atSite,d,bump]
    split_ifs <;> simp
  simp only [dot,zero_mul,add_zero,hd,divAt,Prod.fst_add,Prod.fst_sub,
    mul_one,mul_zero] at hh
  simpa [edges,divergenceS] using hh.symm

def required (H : Face → V) (L : Edge → ℝ) (e : Edge) :=
  L e + dot (dual H e) (lat (R (head e)))

lemma balance_work {F : Edge → V} {s L : Edge → ℝ} {H : Face → V}
    (h : ∀ e, F e = s e • dir e - dual H e) (x : T) :
    divergenceS (required H L) x = work {x} F L (changeX x) (changeS x) := by
  have hp : P (changeX x) = 0 := by rw [changeX,lift_P]; funext e; simp [P,dot]
  have hq : localQ (changeX x) (changeS x) = 0 := by
    rw [changeX,changeS,lift_Q]
    funext f; simp [localQ,curl]
  have hc : curl (changeS x) = 0 := by rw [changeS,lift_c]; funext f; simp [curl]
  let k (f) := -dot (H f) (lat (R (base f)))
  have ht : liftK H k = 0 := by funext f; simp [k,liftK]
  have hw := work_identity H k (changeX x) (changeS x)
    (fun e he => (change_support x e he).1) (fun e he => (change_support x e he).2)
  rw [ht,hq,hc] at hw
  have hz : (∑ f ∈ faces {x}, (dot (H f) ((0 : Face → V) f) + k f * (0 : Face → ℝ) f)) = 0 :=
    sum_eq_zero fun _ _ => by simp [dot]
  rw [hz] at hw
  rw [divergenceS_eq,work]
  apply Eq.trans (zero_add _).symm
  rw [hw,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have he : dot (dir e) (changeX x e) = 0 := congrFun hp e
  rw [h]
  simp only [second,dualScalar,required,Pi.zero_apply,dot,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at he ⊢
  linear_combination -s e * he

section
variable {M : Type} [AddCommGroup M]
private def primitive (f : ℤ → M) (c : M) (i : ℤ) : M :=
  Int.inductionOn' (motive := fun _ => M) i 0 c
    (fun k _ v => v + f k) (fun k _ v => v - f (k-1))

private lemma primitive_diff (f : ℤ → M) (c : M) (i : ℤ) :
    primitive f c (i+1) - primitive f c i = f i := by
  by_cases h : 0 ≤ i
  · unfold primitive
    rw [Int.inductionOn'_add_one h]
    abel
  · have hs : i+1 ≤ 0 := by omega
    have hi : primitive f c (i+1-1) = primitive f c (i+1) - f (i+1-1) :=
      Int.inductionOn'_sub_one hs
    rw [add_sub_cancel_right] at hi
    rw [hi]
    abel


end

/-- Carry the integral divergence to infinity along horizontal lines. -/
lemma integrate_mod (u : Edge → ℝ)
    (hu : ∀ x, ∃ m : ℤ, divergenceS u x = m * (2*π)) :
    ∃ k : Face → ℝ, ∀ e, ∃ m : ℤ, dualScalar k e = u e + m * (2*π) := by
  choose m hm using hu
  let n (e : Edge) : ℤ := if e.2 = 0 then primitive (fun i => m (i+1,e.1.2)) 0 e.1.1 else 0
  have hn (x : T) : n (x,0) - n (x-a,0) = m x := by
    rcases x with ⟨i,j⟩
    simpa [n,a] using primitive_diff (fun r => m (r+1,j)) 0 (i-1)
  let W (e : Edge) : V := (u e + n e * (2*π),0)
  have hh (x) : divAt W x = 0 := by
    have ht : (n (x,0):ℝ) - n (x-a,0) = m x := by exact_mod_cast hn x
    have he (z) (k : Fin 3) (hk : k ≠ 0) : n (z,k) = 0 := by simp [n,hk]
    ext
    · have hv := hm x
      unfold divergenceS at hv
      simp only [divAt,W,Prod.fst_sub,Prod.fst_add,he _ 1 (by decide),he _ 2 (by decide),
        Int.cast_zero,Prod.fst_zero]
      linear_combination hv - (2*π)*ht
    · simp [divAt,W]
  obtain ⟨k,hk⟩ := dual_potential W hh
  refine ⟨fun f => (k f).1,fun e => ⟨n e,?_⟩⟩
  have h := congrArg Prod.fst (congrFun hk e)
  rw [dual_eq] at h
  exact h

theorem face_lift {F : Edge → V} {s L : Edge → ℝ} {H : Face → V}
    (h : ∀ e, F e = s e • dir e - dual H e) (hp : Periodic F L) :
    ∃ k, ∀ e, ∃ m : ℤ, second H k e = L e + m * (2*π) := by
  obtain ⟨k,hk⟩ := integrate_mod (required H L) (fun x => by rw [balance_work h]; exact hp x)
  refine ⟨k,fun e => ?_⟩
  obtain ⟨m,hm⟩ := hk e
  exact ⟨m,by rw [second,hm,required]; ring⟩
end Melting.Lower

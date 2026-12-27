import Orientation.Korn

noncomputable section
open Function
namespace Orientation

lemma d_zero_outside (Λ : Region) (v : T → V) (hv : ∀ x, x ∉ Λ → v x = 0)
    (e : Edge) (he : e ∉ edges Λ) : d v e = 0 := by
  rw [edge_mem_iff, not_or] at he
  simp [d,hv _ he.1,hv _ he.2]

theorem Pd_injective (Λ : Region) (v : T → V) (hv : ∀ x, x ∉ Λ → v x = 0)
    (hp : ∀ e ∈ edges Λ, P (d v) e = 0) : v = 0 := by
  have hn := d_zero_outside Λ v hv
  have he : d v = 0 := by
    apply rigid (edges Λ) _ hn _ (curl_d v)
    intro e
    by_cases h : e ∈ edges Λ
    · exact hp e h
    · simp [P,dot,hn _ h]
  have hv' (x : T) : v x = v 0 := by
    obtain ⟨i,j⟩ := x
    have h₁ (k : ℤ) : v (k+1,j) = v (k,j) := by
      simpa [d,head,tail,a,sub_eq_zero] using congrFun he ((k,j),0)
    have h₂ (k : ℤ) : v (0,k+1) = v (0,k) := by
      simpa [d,head,tail,b,sub_eq_zero] using congrFun he ((0,k),1)
    exact (constant_int (fun k => v (k,j)) h₁ i).trans (constant_int (fun k => v (0,k)) h₂ j)
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset Λ
  exact funext fun y => (hv' y).trans ((hv' x).symm.trans (hv x hx))

lemma support_fill (Λ : Region) (p : Sample Λ) : HasFiniteSupport (B (fill Λ 0 p)) :=
  (edges Λ).finite_toSet.subset fun e he => by_contra fun hn => he (inactive_B p e hn)

lemma charge_adjoint (Λ : Region) (p : Sample Λ) (h : Face → V) :
    faceTest (faces Λ) h (fill Λ 0 p) =
      -∑ e ∈ edges Λ, dot (dual h e) (B (fill Λ 0 p) e) := by
  let X := B (fill Λ 0 p)
  have hl (f : Face) (hf : f ∉ faces Λ) : curl X f = 0 :=
    inactive_curl _ (inactive_B p) f hf
  have hh := adjoint h (support_fill Λ p)
  rw [finsum_eq_sum_of_support_subset _ (s := faces Λ),
    finsum_eq_sum_of_support_subset _ (s := edges Λ)] at hh
  · rw [← hh,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro f _
    simp [curl_B,dot]
    ring
  · intro e he
    by_contra hn
    exact he (by simp [inactive_B p e hn,dot])
  · intro f hf
    by_contra hn
    exact hf (by dsimp only; rw [show curl (B (fill Λ 0 p)) f = 0 from hl f hn]; simp [dot])

def divAt (H : Edge → V) (x : T) :=
  H (x-a,0) - H (x,0) + H (x-b,1) - H (x,1) + H (x-b,2) - H (x-a,2)

/-- The balance of incoming and outgoing edges at each vertex suffices
for a full-plane dual potential. -/
theorem dual_potential (H : Edge → V) (h : ∀ x, divAt H x = 0) :
    ∃ u : Face → V, dual u = H := by
  let A := fun x => -H (x+a,1) - H (x+a,2)
  let D := fun x => H (x+b,0) - H (x+b,2)
  let Y : Edge → V := fun e => if e.2 = 0 then A e.1 else if e.2 = 1 then D e.1
    else D e.1 - A e.1
  have hy : ∀ f, curl Y f = 0 := by
    rintro ⟨x,c⟩
    cases c
    · have hz := h (x+a+b)
      simp [divAt,show x+a+b-a = x+b by abel,show x+a+b-b=x+a by abel] at hz
      simp [curl,Y,A,D,add_right_comm x b a]
      rw [← show -(0 : V) = 0 by simp, ← hz]
      abel
    · simp [curl,Y]
  obtain ⟨v,_,hv⟩ := closed_potential Y hy
  refine ⟨fun f => if f.2 then v f.1 + H (f.1,2) else v f.1, ?_⟩
  funext e
  obtain ⟨x,j⟩ := e
  fin_cases j
  · have hx := hv (x-b,1)
    simp [Y,D,head,tail] at hx
    simp [dual]
    rw [← sub_add_eq_add_sub,hx.symm]
    abel
  · have hx := hv (x-a,0)
    simp [Y,A,head,tail] at hx
    simp [dual]
    rw [← sub_sub,← neg_sub (v x) (v (x-a)),← hx]
    abel
  · simp [dual]

def bump (x : T) (v : V) (y : T) : V := if y = x then v else 0

lemma bump_support (x : T) (v : V) (e : Edge) (he : e ∉ starEdges x) :
    d (bump x v) e = 0 := by
  apply d_zero_outside {x} (bump x v) (by intro y hy; simp only [Finset.mem_singleton] at hy; simp [bump,hy]) e
  simpa [edges] using he

lemma divergence (H : Edge → V) (x : T) (v : V) :
    ∑ e ∈ starEdges x, dot (H e) (d (bump x v) e) = dot (divAt H x) v := by
  have ha : a ≠ 0 := by simp [a]
  have hb : b ≠ 0 := by simp [b]
  have hab : a ≠ b := by simp [a,b]
  have h₁ : x-a+b ≠ x := by simpa [sub_add, sub_eq_zero] using hab
  have h₂ : x-b+a ≠ x := by simpa [sub_add, sub_eq_zero] using hab.symm
  have h₃ : x ≠ x-a := by simpa [eq_sub_iff_add_eq] using ha
  have h₄ : x ≠ x-b := by simpa [eq_sub_iff_add_eq] using hb
  have h₅ : x-a ≠ x-b := by simpa using hab
  simp [starEdges,Finset.sum_insert,d,bump,head,tail,divAt,ha,hb,h₃,h₄,h₃.symm,h₄.symm,h₅,h₁,h₂,dot]
  ring

end Orientation

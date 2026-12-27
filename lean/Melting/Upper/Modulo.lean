import Melting.Upper.Allocation

/-! Recover displacement variables from integer circulation and compare
their values at the original coarse vertices modulo the direct lattice. -/
noncomputable section
open Orientation Real
namespace Melting.Upper.Block

def latHom : T →+ V := ⟨⟨lat,lat_zero⟩,lat_add⟩
abbrev Torus := V ⧸ latHom.range
def reduce : V →+ Torus := QuotientAddGroup.mk' latHom.range

@[simp] lemma reduce_lat (z : T) : reduce (lat z) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr ⟨z,rfl⟩

lemma wave_reduce {v : V} (hv : reciprocal v) {a b : V} (he : reduce a = reduce b) :
    cos (dot v a) = cos (dot v b) := by
  obtain ⟨z,hz⟩ := AddMonoidHom.mem_range.mp (show a-b ∈ latHom.range from
    QuotientAddGroup.eq_iff_sub_mem.mp he)
  change lat z = a-b at hz
  obtain ⟨n,hn⟩ := reciprocal_integer hv
  have h : dot v a = dot v b + n z * (2*π) := by
    rw [← hn,hz]
    simp [dot]; ring
  rw [h,cos_add_int_mul_two_pi]

def Potential (X : Edge → V) (u : T → Torus) :=
  ∀ e, reduce (X e) = u (head e) - u (tail e)

lemma sample_potential (s : State) : Potential (B s) (fun i => reduce (u s i)) := by
  intro e
  simp [B,Orientation.d]

lemma potential_exists {X : Edge → V} (h : IntegralCurls X) : ∃ u, Potential X u := by
  have hc (f) : curl (fun e => reduce (X e)) f = 0 := by
    have he : curl (fun e => reduce (X e)) f = reduce (curl X f) := by
      unfold curl; split <;> simp
    obtain ⟨z,hz⟩ := h f
    rw [he,hz,reduce_lat]
  obtain ⟨u,_,hu⟩ := closed_potential _ hc
  exact ⟨u,hu⟩

lemma realize_box {Λ : Region} (hΛ : IsBox Λ) {X : Edge → V}
    (hx : ∀ e, e ∉ edges Λ → X e = 0) (hc : IntegralCurls X) :
    ∃ p : Sample Λ, sampleB p = X := by
  obtain ⟨v,hv⟩ := potential_exists hc
  obtain ⟨c,hc⟩ := exterior_constant hΛ v fun e he =>
    sub_eq_zero.mp (by rw [← hv,hx e he,map_zero])
  choose y hy using fun i => (show ∃ x, reduce x = v i-c from
    QuotientAddGroup.mk_surjective _)
  let z : Disp Λ := fun i => latticeCoords (y i)
  have hu (p : Slip Λ) (i : T) : reduce (u (fill Λ 0 (p,z)) i) = v i - c := by
    by_cases h : i ∈ Λ
    · simpa [u,fill,z,h,cart_latticeCoords] using hy i
    · simp [u,fill,h,hc i h,show cart 0 = 0 by simp [cart]]
  have hi (j : ↥(edges Λ)) :
      ∃ m, lat m = Orientation.d (u (fill Λ 0 (0,z))) j - X j := by
    have ht : reduce (Orientation.d (u (fill Λ 0 (0,z))) j) = reduce (X j) := by
      rw [Orientation.d,map_sub,hu,hu,hv]; abel
    exact AddMonoidHom.mem_range.mp (QuotientAddGroup.eq_iff_sub_mem.mp ht :
      Orientation.d (u (fill Λ 0 (0,z))) j - X j ∈ latHom.range)
  choose p hp using hi
  refine ⟨(p,z),?_⟩
  funext i
  by_cases h : i ∈ edges Λ
  · have he : (fill Λ 0 (p,z)).2 i = p ⟨i,h⟩ := by simp [fill,h]
    rw [sampleB,B,he,hp]
    change Orientation.d (u (fill Λ 0 (0,z))) i - (Orientation.d (u (fill Λ 0 (0,z))) i-X i) = _
    abel
  · rw [sampleB,inactive_B _ i h,hx i h]

def East (X : Edge → V) (v : T → Torus) :=
  (∀ x, reduce (X (x,0)) = v (x+a) - v x) ∧
  (∀ x, reduce (X (x,1)) = v (x+b) - v x)

lemma Potential.east {X : Edge → V} {v} (h : Potential X v) : East X v :=
  ⟨fun i => h (i,0),fun i => h (i,1)⟩

lemma East.unique {X : Edge → V} {v w : T → Torus} (h : East X v) (h' : East X w)
    (z : T) : v z - w z = v 0 - w 0 := by
  have swap {a b c d : Torus} (h : a-b = c-d) : a-c = b-d := by
    apply sub_eq_zero.mp
    rw [show a-c-(b-d) = (a-b)-(c-d) by abel,h,sub_self]
  have ha (x) : v (x+a)-w (x+a) = v x-w x := by
    have hh := (h.1 x).symm.trans (h'.1 x)
    exact swap hh
  have hb (x) : v (x+b)-w (x+b) = v x-w x :=
    swap ((h.2 x).symm.trans (h'.2 x))
  obtain ⟨i,j⟩ := z
  exact (constant_int (fun t => v (t,j)-w (t,j)) (fun t => by simpa [a] using ha (t,j)) i).trans
    (constant_int (fun t => v (0,t)-w (0,t)) (fun t => by simpa [b] using hb (0,t)) j)

lemma East.contract {X : Edge → V} {Q : Face → Fin 4 → V} {v : T → Torus}
    (h : East (double X Q) v) : East X (fun x => v (x+x)) := by
  have h2 (x : V) : reduce (half x) + reduce (half x) = reduce x := by
    rw [← map_add,show half x + half x = x by unfold half; module]
  constructor
  · intro x
    have h₁ := h.1 (cells x 0)
    have h₂ := h.1 (cells x 1)
    rw [double_cells] at h₁ h₂
    change reduce (half (X (x,0))) = _ at h₁ h₂
    rw [← h2]
    conv_lhs => lhs; rw [h₁]
    conv_lhs => rhs; rw [h₂]
    change v (x+x+a)-v (x+x)+(v (x+x+a+a)-v (x+x+a)) = v (x+a+(x+a))-v (x+x)
    rw [show x+a+(x+a) = x+x+a+a by abel]
    abel
  · intro x
    have h₁ := h.2 (cells x 0)
    have h₂ := h.2 (cells x 2)
    rw [double_cells] at h₁ h₂
    change reduce (half (X (x,1))) = _ at h₁ h₂
    rw [← h2]
    conv_lhs => lhs; rw [h₁]
    conv_lhs => rhs; rw [h₂]
    change v (x+x+b)-v (x+x)+(v (x+x+b+b)-v (x+x+b)) = v (x+b+(x+b))-v (x+x)
    rw [show x+b+(x+b) = x+x+b+b by abel]
    abel

lemma subdivision_potential {X : Edge → V} {d : ℕ} {Q : Charges d} {v : T → Torus}
    (h : East (subdivide d X Q) v) : East X (fun i => v ((2^d:ℕ) • i)) := by
  induction d generalizing X with
  | zero => simpa [subdivide] using h
  | succ k ih =>
    rw [subdivide] at h
    have h' := (ih h).contract
    simpa only [pow_succ,mul_smul,two_smul] using h'

end Melting.Upper.Block

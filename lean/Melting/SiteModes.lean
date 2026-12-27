import Melting.SiteHaar
import Melting.FlowSeries

noncomputable section
open Orientation Real MeasureTheory
namespace Melting.Hot

def gamma (u : V) : V := (-3*u.2/2, √3*(u.1+u.2/2))
def unGamma (u : V) : V := (u.2/√3 + u.1/3,-2*u.1/3)
def dualVec (l : Label) : V :=
  (2*π*((l.1.1:ℝ)-2*l.1.2)/3, 2*π*l.1.1/√3)
def dualZ (l : Label) : ℝ := 2*π*l.2

@[simp] lemma dualVec_zero : dualVec 0 = 0 := by simp [dualVec]
@[simp] lemma dualZ_zero : dualZ 0 = 0 := by simp [dualZ]
@[simp] lemma gamma_zero : gamma 0 = 0 := by simp [gamma]
lemma gamma_sub (u v : V) : gamma (u-v) = gamma u - gamma v := by
  ext <;> simp [gamma] <;> ring
lemma gamma_smul (a : ℝ) (u : V) : gamma (a • u) = a • gamma u := by
  ext <;> simp [gamma] <;> ring
lemma gamma_cast (x : T) : gamma ((x.1:ℝ),x.2) = lat (R x) := by
  ext <;> simp [gamma,lat,R,cart] <;> ring
lemma gamma_inv (u : V) : gamma (unGamma u) = u := by
  have hr : (√3 : ℝ) ≠ 0 := by positivity
  ext <;> simp [gamma,unGamma] <;> field_simp <;> ring

lemma gamma_pair (z : Label) (x : Offset) :
    dot (dualVec z) (gamma x.1) + dualZ z*x.2 = 2*π*pairing z x := by
  have hr : (√3 : ℝ) ≠ 0 := by positivity
  simp [dualVec,dualZ,pairing,dot,gamma]; field_simp; ring

variable {Λ : Region}

def siteLink (z : Sites Λ) (e : Edge) : Offset :=
  let A := zeroExtend z (tail e)
  let B := zeroExtend z (head e)
  let l := head e - tail e
  (B.1 - A.1 - A.2 • ((l.1:ℝ),(l.2:ℝ)), A.2 - B.2)

def pointV (z : Sites Λ) (x : T) := gamma (zeroExtend z x).1
def pointZ (z : Sites Λ) (x : T) := (zeroExtend z x).2
def insertion (x y : T) (k : V) (a : ℝ) (z : Sites Λ) :=
  (dot k (pointV z x - pointV z y) + a*(pointZ z x - pointZ z y)) / (2*π)

abbrev Modes (Λ : Region) := ↥(edges Λ) → Label
def spread (z : Modes Λ) (e : Edge) : Label := if h : e ∈ edges Λ then z ⟨e,h⟩ else 0

lemma link_work (z : Sites Λ) (l : Flow) (e : Edge) :
    work (dualVec ∘ l) (dualZ ∘ l) (pointV z) (pointZ z) e =
      2*π*pairing (l e) (siteLink z e) := by
  rw [← gamma_pair]
  dsimp only [work,Function.comp_apply,siteLink,pointV,pointZ,d]
  rw [gamma_sub,gamma_sub,gamma_smul,gamma_cast]
  ring

lemma extend_add (z t : Sites Λ) (x) : zeroExtend (z+t) x = zeroExtend z x + zeroExtend t x := by
  unfold zeroExtend; split <;> simp
lemma extend_smul (r : ℝ) (z : Sites Λ) (x) : zeroExtend (r • z) x = r • zeroExtend z x := by
  unfold zeroExtend; split <;> simp

def mode (x y : T) (k : V) (a : ℝ) (l : Modes Λ) : Sites Λ →ₗ[ℝ] ℝ where
  toFun z := (∑ e, pairing (l e) (siteLink z e)) + insertion x y k a z
  map_add' z t := by
    rw [add_add_add_comm (∑ e, pairing (l e) (siteLink z e)),← Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl; intro e _
      simp [pairing,siteLink,extend_add]; ring
    · simp [insertion,pointV,pointZ,gamma,extend_add,dot]; ring
  map_smul' r z := by
    simp only [RingHom.id_apply,smul_eq_mul,mul_add,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro e _
      simp [pairing,siteLink,extend_smul]; ring
    · simp [insertion,pointV,pointZ,gamma,extend_smul,dot]; ring

def WithPeriod (k : V) (a : ℝ) := reciprocal k ∧ ∃ n : ℤ, a = n*(2*π)

lemma extend_cast (m : Lifts Λ) (x) :
    zeroExtend (lifts Λ m) x = castLabel (zeroExtend m x) := by
  unfold zeroExtend; split <;> simp [lifts,castLabel]; rfl

lemma mode_int {k : V} {a : ℝ} (h : WithPeriod k a) (x y : T) (l : Modes Λ)
    (m : Lifts Λ) : ∃ n : ℤ, mode x y k a l (lifts Λ m) = n := by
  obtain ⟨hv,n,rfl⟩ := h
  obtain ⟨p,hp⟩ := reciprocal_integer hv
  let U := zeroExtend m
  let v := R (U x).1 - R (U y).1
  have he : insertion x y k (n*(2*π)) (lifts Λ m) =
      ((p v + n*((U x).2-(U y).2) : ℤ) : ℝ) := by
    simp only [insertion,pointV,pointZ,extend_cast,castLabel,gamma_cast,← lat_sub,hp,v,U]
    push_cast; field_simp
  let N := fun e : ↥(edges Λ) =>
    let i := U (tail e)
    let j := U (head e)
    let b := head e - tail e
    (l e).1.1 * (j.1.1-i.1.1-i.2*b.1) + (l e).1.2 * (j.1.2-i.1.2-i.2*b.2) +
      (l e).2 * (i.2-j.2)
  refine ⟨(∑ e, N e) + (p v + n*((U x).2-(U y).2)),?_⟩
  change (∑ e, pairing (l e) (siteLink (lifts Λ m) e)) + _ = _
  rw [Int.cast_add,he,Int.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  simp [N,U,pairing,siteLink,extend_cast,castLabel]

lemma mode_balance (x y : T) (k : V) (a : ℝ) (l : Modes Λ) :
    (∀ z, mode x y k a l z = 0) ↔
      Balance Λ (edges Λ) x y k a (dualVec ∘ spread l) (dualZ ∘ spread l) := by
  have he (z : Sites Λ) : (∑ e ∈ edges Λ,
      work (dualVec ∘ spread l) (dualZ ∘ spread l) (pointV z) (pointZ z) e) +
      dot k (pointV z x - pointV z y) + a * (pointZ z x - pointZ z y) =
      2*π * mode x y k a l z := by
    simp_rw [link_work]
    rw [← Finset.sum_attach (edges Λ),← Finset.mul_sum]
    have hs (e : ↥(edges Λ)) : spread l e = l e := by simp [spread,e.property]
    simp only [hs,mode,LinearMap.coe_mk,AddHom.coe_mk,Finset.univ_eq_attach,insertion]
    field_simp
    ring
  constructor
  · intro h v t hv ht
    let z : Sites Λ := fun i => (unGamma (v i),t i)
    have hz (i : T) : zeroExtend z i = (unGamma (v i),t i) := by
      unfold zeroExtend; split
      · rfl
      next hn => simp [hv i hn,ht i hn,unGamma]; rfl
    have h₁ : pointV z = v := by funext i; rw [pointV,hz,gamma_inv]
    have h₂ : pointZ z = t := by funext i; rw [pointZ,hz]
    rw [← h₁,← h₂,he,h,mul_zero]
  · intro h z
    have hh := h (pointV z) (pointZ z) (fun i hi => by simp [pointV,zeroExtend,hi])
      (fun i hi => by simp [pointZ,zeroExtend,hi])
    rw [he] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by positivity)

end Melting.Hot

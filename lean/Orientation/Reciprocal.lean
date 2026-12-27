import Orientation.Reduction

/-! Reciprocal phases and integer paths on the full lattice.
Paths may leave the active region or cross holes. -/
noncomputable section
open Real
namespace Orientation

def Routes (x y : T) (p : Edge →₀ ℤ) : Prop :=
  ∀ u : T → ℝ, (p.sum fun e m => (m:ℝ) * (u (head e) - u (tail e))) = u x - u y

lemma routes_zero (x : T) : Routes x x 0 := by intro u; simp
lemma routes_single (e : Edge) : Routes (head e) (tail e) (Finsupp.single e 1) := by
  intro u
  rw [Finsupp.sum_single_index (by simp)]
  simp

lemma Routes.sub {x y z : T} {p p' : Edge →₀ ℤ} (h : Routes x y p) (k : Routes z y p') :
    Routes x z (p-p') := by
  intro u
  rw [Finsupp.sum_sub_index (by intros; push_cast; ring),h u,k u]
  ring

lemma Routes.trans {x y z : T} {p p' : Edge →₀ ℤ} (h : Routes x y p) (k : Routes y z p') :
    Routes x z (p+p') := by
  intro u
  rw [Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),h u,k u]
  ring

theorem routes_exist (x y : T) : ∃ p, Routes x y p := by
  let R := fun z => ∃ p, Routes z 0 p
  have step (e : Edge) : R (head e) = R (tail e) := by
    apply propext
    constructor
    · rintro ⟨p,h⟩
      exact ⟨_,((routes_zero _).sub (routes_single e)).trans h⟩
    · rintro ⟨p,h⟩
      exact ⟨_,(routes_single e).trans h⟩
  have allR (w : T) : R w := by
    obtain ⟨i,j⟩ := w
    have hv (t : ℤ) : R (i,t+1) = R (i,t) := by
      simpa [head,tail,b] using step ((i,t),1)
    have hh (t : ℤ) : R (t+1,0) = R (t,0) := by
      simpa [head,tail,a] using step ((t,0),0)
    rw [constant_int (fun t => R (i,t)) hv j,constant_int (fun t => R (t,0)) hh i]
    exact ⟨_,routes_zero _⟩
  obtain ⟨p,hp⟩ := allR x
  obtain ⟨q,hq⟩ := allR y
  exact ⟨_,hp.sub hq⟩

theorem reciprocal_integer {v : V} (hv : reciprocal v) :
    ∃ n : T → ℤ, ∀ z, dot v (lat z) = (n z : ℝ) * (2*π) := by
  obtain ⟨⟨m,hm⟩,⟨l,hl⟩⟩ := hv
  refine ⟨fun z => z.1*m+z.2*l,fun z => ?_⟩
  simp [dot,lat,cart,a,b] at hm hl ⊢
  linarith only [congrArg (fun t => (z.1:ℝ)*t) hm,congrArg (fun t => (z.2:ℝ)*t) hl]

theorem position_path {x y : T} {p : Edge →₀ ℤ} (hp : Routes x y p) {v : V}
    (hv : reciprocal v) (s : State) :
    position v x y s = cos (edgeTest p.support (fun e => (p e:ℝ) • v) s) := by
  obtain ⟨n,hn⟩ := reciprocal_integer hv
  have he (e : Edge) :
      dot ((p e:ℝ) • v) (B s e) =
        (p e:ℝ) * (dot v (u s (head e)) - dot v (u s (tail e))) -
        ((p e * n (s.2 e) : ℤ):ℝ) * (2*π) := by
    rw [Int.cast_mul,mul_assoc (p e:ℝ) _ (2*π),← hn]
    simp [B,d,dot]
    ring
  have hd := hp (fun x => dot v (u s x))
  unfold Finsupp.sum at hd
  unfold position edgeTest
  simp_rw [he]
  rw [Finset.sum_sub_distrib,hd,← Finset.sum_mul,← Int.cast_sum,cos_sub_int_mul_two_pi]
  congr 1
  simp [dot]
  ring

end Orientation

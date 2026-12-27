import Melting.Upper.ActivityHolo

/-! Local activities as periodic functions of the vertex variables.
A patch uses just the covered edges, marked faces and selected edges. -/
noncomputable section
open Orientation Real MeasureTheory Finset
namespace Melting.Upper

variable {Λ : Region} {E F D : Type} [Fintype E] [Fintype F] [Fintype D]

structure Patch (Λ : Region) (E F D : Type) [Fintype E] [Fintype F] extends Marks E F where
  cover : E → Edge
  select : D → Edge
  charge : (E → T) → F → T
  curl : ∀ i, incidence c (liftArray (vec ∘ i)) = liftArray (vec ∘ charge i)
  closed : ∀ v : Disp Λ, incidence c (liftArray (link v ∘ cover)) = 0

def liftLink (m : SiteShift Λ) (e : Edge) :=
  zeroExtend m (head e) - zeroExtend m (tail e)

lemma link_add (x y : Disp Λ) (e : Edge) : link (x+y) e = link x e + link y e := by
  unfold link zeroExtend
  split <;> split <;> simp <;> abel

lemma link_sub (x y : Disp Λ) (e : Edge) : link (x-y) e = link x e - link y e := by
  have h := link_add (x-y) y e
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma link_lifts (m : SiteShift Λ) (e : Edge) :
    link (lifts Λ m) e = vec (liftLink m e) := by
  unfold link liftLink zeroExtend
  split <;> split <;> ext <;> simp [lifts,vec]

namespace Patch

variable (P : Patch Λ E F D) {κ K C t : ℝ} {n : ℕ} (hk : 1 ≤ κ) (hu : κ ≤ K)

def offsetAt (edge : E → Edge) (z : Disp Λ) (X : E → CV) :=
  fun e => liftR (link z (edge e)) - X e

def value (P : Patch Λ E F D) (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (t : ℝ)
    (X : E → CV) (Y : D → CV) (z : Disp Λ) :=
  localWeight hk hu n t (offsetAt P.cover z X) P.charge (incidence P.c X)
    (offsetAt P.select z Y)

omit [Fintype D] in
lemma compatible (z : Disp Λ) (X : E → CV) :
    P.toMarks.Compatible (offsetAt P.cover z X) P.charge (incidence P.c X) := by
  intro i f
  let r := liftArray (vec ∘ i) + (liftArray (link z ∘ P.cover) - X)
  have h : incidence P.c r = liftArray (vec ∘ P.charge i) - incidence P.c X := by
    unfold r
    rw [map_add,map_sub,P.curl,P.closed,zero_sub,← sub_eq_add_neg]
  exact congrFun h.symm f

omit [Fintype E] in
lemma offset_imag (edge : E → Edge) (z : Disp Λ) (X : E → CV) (e : E) :
    ‖imaginary (offsetAt edge z X e)‖ = ‖imaginary (X e)‖ := by
  rw [show imaginary (offsetAt edge z X e) = -imaginary (X e) by
    simp [offsetAt,imaginary,liftR],norm_neg]

lemma bound (H : Parameters K t C n) {X : E → CV} {Y : D → CV}
    (hX : ∀ e, ‖imaginary (X e)‖ ≤ 1) (hY : ∀ j, ‖imaginary (Y j)‖ ≤ 1) (z : Disp Λ) :
    ‖P.value hk hu n t X Y z‖ ≤ (activity^3)^Fintype.card F * activity^Fintype.card D :=
  H.local_bound hk hu (P.compatible z X)
    (fun e => (offset_imag _ _ _ _).le.trans (hX e))
    (fun j => (offset_imag _ _ _ _).le.trans (hY j))

lemma supported (X : E → CV) (Y : D → CV) (n : ℕ) (t : ℝ)
    {S : Finset Edge} (he : ∀ e, P.cover e ∈ S) (hj : ∀ j, P.select j ∈ S) :
    SupportedOn S (P.value hk hu n t X Y) := by
  intro z z' h
  have h₁ : offsetAt P.cover z X = offsetAt P.cover z' X := by
    funext e; rw [offsetAt,offsetAt,h _ (he e)]
  have h₂ : offsetAt P.select z Y = offsetAt P.select z' Y := by
    funext j; rw [offsetAt,offsetAt,h _ (hj j)]
  rw [value,value,h₁,h₂]

omit [Fintype D] in
lemma lift_charge (m : SiteShift Λ) (i : E → T) :
    P.charge ((liftLink m ∘ P.cover)+i) = P.charge i := by
  have h : liftArray (vec ∘ ((liftLink m ∘ P.cover)+i)) =
      liftArray (link (lifts Λ m) ∘ P.cover) + liftArray (vec ∘ i) := by
    funext e; simp [liftArray,link_lifts]
  have hh : liftArray (vec ∘ P.charge ((liftLink m ∘ P.cover)+i)) =
      liftArray (vec ∘ P.charge i) := by
    rw [← P.curl,h,map_add,P.closed,zero_add,P.curl]
  funext f
  have he := liftR_inj (congrFun hh f)
  simpa [Function.comp,vec,Prod.ext_iff] using he

lemma periodic (X : E → CV) (Y : D → CV) (n : ℕ) (t : ℝ) :
    PeriodicSites (P.value hk hu n t X Y) := by
  intro m z
  let a := liftLink m ∘ P.cover
  have hc (i : E → T) :
      covered hk hu n t (offsetAt P.cover (lifts Λ m+z) X) P.charge (incidence P.c X) i =
      covered hk hu n t (offsetAt P.cover z X) P.charge (incidence P.c X) (a+i) := by
    have hk' (e : E) : kernel t (offsetAt P.cover (lifts Λ m+z) X e) (i e) =
        kernel t (offsetAt P.cover z X e) ((a+i) e) := by
      simp only [kernel,liftHeat,offsetAt,link_add,link_lifts,liftR_add,Pi.add_apply,
        vec_add,a,Function.comp_apply]
      congr 2; abel
    unfold covered
    rw [P.lift_charge]
    exact congrArg (fun c => c * _) (prod_congr rfl fun e _ => hk' e)
  have he (j : D) : deltaEdge t (offsetAt P.select (lifts Λ m+z) Y j) =
      deltaEdge t (offsetAt P.select z Y j) := by
    rw [deltaEdge,deltaEdge,offsetAt,offsetAt,link_add,link_lifts,
      liftR_add,add_sub_assoc,theta_periodic]
  unfold value localWeight
  simp_rw [he,hc]
  rw [integral_add_left_eq_self]

lemma gradient (X : E → CV) (Y : D → CV) (n : ℕ) (t : ℝ) (v z : Disp Λ) :
    P.value hk hu n t (X+liftArray (link v ∘ P.cover)) (Y+liftArray (link v ∘ P.select)) z =
      P.value hk hu n t X Y (z-v) := by
  have he {I : Type} (e : I → Edge) (Z : I → CV) :
      offsetAt e z (Z+liftArray (link v ∘ e)) = offsetAt e (z-v) Z := by
    funext i
    simp [offsetAt,liftArray,link_sub]
    abel
  rw [value,value,map_add,P.closed,add_zero,he,he]

def uninserted (P : Patch Λ E F D) (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (t : ℝ)
    (X : E → CV) (Y : D → CV) :=
  ∫ z in cell Λ, P.value hk hu n t X Y z

theorem real_gradient (X : E → CV) (Y : D → CV) (n : ℕ) (t : ℝ) (v : Disp Λ) :
    P.uninserted hk hu n t (X+liftArray (link v ∘ P.cover)) (Y+liftArray (link v ∘ P.select)) =
      P.uninserted hk hu n t X Y := by
  unfold uninserted
  simp_rw [P.gradient hk hu X Y n t v,sub_eq_neg_add]
  exact site_shift (P.periodic hk hu X Y n t) (-v)

end Patch
end Melting.Upper

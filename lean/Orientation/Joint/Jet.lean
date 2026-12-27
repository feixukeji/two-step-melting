import Orientation.Joint.Reduction

/-! A discrete first-order jet. The differential at x acts on lattice
increments. Distances are the maximum of the two coordinate differences. -/
noncomputable section
open Real
namespace Orientation.Joint

lemma sep_dist (f g : Face) : (sep f g : ℝ) = dist f.1 g.1 := by
  have hn : 0 ≤ boxDist f.1 g.1 := le_max_of_le_left (abs_nonneg _)
  rw [sep,← Int.cast_natCast,Int.toNat_of_nonneg hn,boxDist,dist_comm,dist_eq_norm]
  simp [Prod.norm_def,Int.norm_eq_abs]

abbrev Slope := T →+ ℝ
abbrev Jet := T → ℝ × Slope

def times (u v : Jet) : Jet := fun x =>
  ((u x).1 * (v x).1, (u x).1 • (v x).2 + (v x).1 • (u x).2)

def err (u : Jet) (x y : T) := (u y).1 - (u x).1 - (u x).2 (y-x)

structure SmoothOn (o : T) (R : ℝ) (u : Jet) (H : ℝ) : Prop where
  rem : ∀ x y, dist x o ≤ R → dist y o ≤ R → |err u x y| ≤ H * dist y x ^ 2
  lip : ∀ x y, dist x o ≤ R → dist y o ≤ R →
    ∀ a, |(u y).2 a - (u x).2 a| ≤ H * dist y x * ‖a‖

structure Band (o : T) (s : ℝ) (u : Jet) (H : ℝ) : Prop extends SmoothOn o (8*s) u H where
  val : ∀ x, dist x o ≤ 8*s → |(u x).1| ≤ H * s^2
  grad : ∀ x, dist x o ≤ 8*s → ∀ a, |(u x).2 a| ≤ H * s * ‖a‖
  diff : ∀ x y, dist x o ≤ 8*s → dist y o ≤ 8*s →
    |(u y).1 - (u x).1| ≤ H * s * dist y x

variable {o : T} {R s A B : ℝ} {u v : Jet}

lemma bound_mul {a b p q : ℝ} (h : |a| ≤ p) (g : |b| ≤ q) : |a*b| ≤ p*q := by
  rw [abs_mul]
  exact mul_le_mul h g (abs_nonneg _) ((abs_nonneg _).trans h)

lemma bound_add {a b p q : ℝ} (h : |a| ≤ p) (g : |b| ≤ q) : |a+b| ≤ p+q :=
  (abs_add_le _ _).trans (add_le_add h g)

lemma SmoothOn.add (hu : SmoothOn o R u A) (hv : SmoothOn o R v B) :
    SmoothOn o R (u+v) (A+B) := by
  constructor
  · intro x y hx hy
    rw [show err (u+v) x y = err u x y + err v x y by simp [err]; ring,add_mul]
    exact bound_add (hu.rem _ _ hx hy) (hv.rem _ _ hx hy)
  · intro x y hx hy a
    simp only [Pi.add_apply,Prod.snd_add,AddMonoidHom.add_apply,add_mul]
    rw [show (u y).2 a + (v y).2 a - ((u x).2 a + (v x).2 a) =
      ((u y).2 a - (u x).2 a) + ((v y).2 a - (v x).2 a) by ring]
    exact bound_add (hu.lip _ _ hx hy _) (hv.lip _ _ hx hy _)

lemma SmoothOn.restrict {z : T} {r : ℝ} (h : SmoothOn o R u A)
    (hs : ∀ x, dist x z ≤ r → dist x o ≤ R)
    (he : ∀ x, dist x z ≤ r → v x = u x) : SmoothOn z r v A := by
  constructor
  · intro x y hx hy
    simpa only [err,he x hx,he y hy] using h.rem _ _ (hs _ hx) (hs _ hy)
  · intro x y hx hy a
    rw [he x hx,he y hy]
    exact h.lip _ _ (hs _ hx) (hs _ hy) a

lemma SmoothOn.mono (h : SmoothOn o R u A) (hle : A ≤ B) : SmoothOn o R u B :=
  ⟨fun _ _ hx hy => (h.rem _ _ hx hy).trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)),
   fun _ _ hx hy _ => (h.lip _ _ hx hy _).trans (mul_le_mul_of_nonneg_right
     (mul_le_mul_of_nonneg_right hle dist_nonneg) (norm_nonneg _))⟩

lemma Band.of_estimates (hs : 0 ≤ s) (ha : 0 ≤ A) (hu : SmoothOn o (8*s) u A)
    (hf : ∀ x, dist x o ≤ 8*s → |(u x).1| ≤ 64*A*s^2)
    (hg : ∀ x, dist x o ≤ 8*s → ∀ a, |(u x).2 a| ≤ 8*A*s*‖a‖) :
    Band o s u (64*A) := by
  refine ⟨hu.mono (by linarith),hf,fun x hx a => (hg x hx a).trans ?_,?_⟩
  · linarith only [show 0 ≤ A*s*‖a‖ by positivity]
  intro x y hx hy
  have hd : dist y x ≤ 16*s := by linarith [dist_triangle_right y x o]
  have hb := bound_add (hu.rem _ _ hx hy) (hg x hx (y-x))
  rw [err,sub_add_cancel,← dist_eq_norm] at hb
  linarith only [hb,mul_le_mul_of_nonneg_right hd (show 0 ≤ A*dist y x by positivity),
    show 0 ≤ A*s*dist y x by positivity]

lemma Band.times (hu : Band o s u A) (hv : Band o s v B) (hs : 0 ≤ s)
    (ha : 0 ≤ A) (hb : 0 ≤ B) : Band o s (times u v) (4*A*B*s^2) := by
  constructor
  · constructor
    · intro x y hx hy
      have h := bound_add (bound_add (bound_mul (hu.val _ hx) (hv.rem _ _ hx hy))
        (bound_mul (hv.val _ hx) (hu.rem _ _ hx hy)))
        (bound_mul (hu.diff _ _ hx hy) (hv.diff _ _ hx hy))
      rw [show err (Joint.times u v) x y =
          ((u x).1 * err v x y + (v x).1 * err u x y) +
            ((u y).1-(u x).1)*((v y).1-(v x).1) by simp [Joint.times,err]; ring]
      exact h.trans (by linarith only [show 0 ≤ A*B*s^2*dist y x^2 by positivity])
    · intro x y hx hy a
      have h := bound_add (bound_add (bound_mul (hu.val _ hx) (hv.lip _ _ hx hy a))
        (bound_mul (hu.diff _ _ hx hy) (hv.grad _ hy a)))
        (bound_add (bound_mul (hv.val _ hx) (hu.lip _ _ hx hy a))
          (bound_mul (hv.diff _ _ hx hy) (hu.grad _ hy a)))
      rw [show (Joint.times u v y).2 a - (Joint.times u v x).2 a =
         ((u x).1*((v y).2 a-(v x).2 a) + ((u y).1-(u x).1)*(v y).2 a) +
         ((v x).1*((u y).2 a-(u x).2 a) + ((v y).1-(v x).1)*(u y).2 a) by
          simp [Joint.times]; ring]
      exact h.trans_eq (by ring)
  · intro x hx
    exact (bound_mul (hu.val x hx) (hv.val x hx)).trans
      (by linarith only [show 0 ≤ A*B*s^4 by positivity])
  · intro x hx a
    simp only [Joint.times,AddMonoidHom.add_apply,AddMonoidHom.smul_apply,smul_eq_mul]
    exact (bound_add (bound_mul (hu.val x hx) (hv.grad x hx a))
      (bound_mul (hv.val x hx) (hu.grad x hx a))).trans
      (by linarith only [show 0 ≤ A*B*s^3*‖a‖ by positivity])
  · intro x y hx hy
    rw [show (Joint.times u v y).1 - (Joint.times u v x).1 =
      (u x).1*((v y).1-(v x).1) + (v y).1*((u y).1-(u x).1) by simp [Joint.times]; ring]
    exact (bound_add (bound_mul (hu.val _ hx) (hv.diff _ _ hx hy))
      (bound_mul (hv.val _ hy) (hu.diff _ _ hx hy))).trans
      (by linarith only [show 0 ≤ A*B*s^3*dist y x by positivity])

end Orientation.Joint

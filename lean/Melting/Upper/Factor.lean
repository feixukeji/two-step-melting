import Melting.Upper.Incidence

/-! Exact cancellation of the tilt against the translation of the Gaussian.
The common normalizations of the heat kernels are suppressed on both sides. -/
noncomputable section
open Orientation Real Finset
namespace Melting.Upper

variable {κ K : ℝ} (hk : 1 ≤ κ) (hu : κ ≤ K) {n : ℕ}

def logMoment (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (q : CV) :=
  (globalChart hk hu (average n q)).2.1
def amplitude (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (q : CV) :=
  (globalChart hk hu (average n q)).2.2
def legendre (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (q : CV) :=
  bil (tilt hk hu (average n q)) q - n * logMoment hk hu n q

lemma atom_factor (hn : 0 < n) (b : T) (q : CV) (hq : ‖imaginary (average n q)‖ ≤ width K) :
    (W κ n b:ℂ) =
      (amplitude hk hu n q / n) * (1 + globalError hk hu n b q) *
      Complex.exp (-(legendre hk hu n q) -
        bil (tilt hk hu (average n q)) (liftR (vec b)-q)) := by
  have ha : amplitude hk hu n q ≠ 0 :=
    global_amp_ne hk hu (hq.trans_lt (by unfold width; linarith [chart_pos K]))
  have he : -legendre hk hu n q - bil (tilt hk hu (average n q)) (liftR (vec b)-q) =
      -(pair (tilt hk hu (average n q)) (vec b) - n * logMoment hk hu n q) := by
    simp [legendre,bil,pair,liftR]; ring
  let x := pair (tilt hk hu (average n q)) (vec b) - n * logMoment hk hu n q
  rw [he]
  change _ = amplitude hk hu n q / (n:ℂ) *
    (1 + ((n:ℂ)*W κ n b * Complex.exp x / amplitude hk hu n q - 1)) * Complex.exp (-x)
  rw [add_sub_cancel,Complex.exp_neg]
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hx := Complex.exp_ne_zero x
  field_simp

variable {E F : Type} [Fintype E] [Fintype F]

def heatLog (t : ℝ) (u : E → CV) := ∑ e, -(gram (u e) (u e))/(2*(t:ℂ))
def heat (t : ℝ) (u : E → CV) := Complex.exp (heatLog t u)

lemma heat_translation {t : ℝ} (ht : 0 < t) (c : F → E → ℝ) (x : E → CV) (h : F → CV) :
    heatLog t (x - (t:ℂ) • adjoint c h) =
      heatLog t x - (t:ℂ)/2 * (∑ e, gram (adjoint c h e) (adjoint c h e)) +
        ∑ i, bil (h i) (incidence c x i) := by
  rw [← adjoint_identity,heatLog,heatLog,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp [gram,bil]
  field_simp
  ring

def scalarFactor (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (t : ℝ) (c : F → E → ℝ) (q : F → CV) :=
  let u := adjoint c (tiltArray hk hu n q)
  (∏ i, amplitude hk hu n (q i)/n) *
    Complex.exp ((∑ i, -legendre hk hu n (q i)) - (t:ℂ)/2 * (∑ e, gram (u e) (u e)))

/-- The factorization holds before any sum over integer lifts or site integral.
Both q and the translated field X can be complex. -/
theorem factor (hn : 0 < n) {t : ℝ} (ht : 0 < t) (c : F → E → ℝ)
    (X Y T : E → CV) (q : F → CV) (b : F → Orientation.T)
    (hq : InTube n K q) (hX : incidence c X = q) (hb : incidence c T = liftArray (vec ∘ b))
    (hY : X = Y - (t:ℂ) • adjoint c (tiltArray hk hu n q)) :
    heat t (T-Y) * (∏ i, (W κ n (b i):ℂ)) =
      scalarFactor hk hu n t c q *
        (heat t (T-X) * (∏ i, (1 + globalError hk hu n (b i) (q i)))) := by
  let h := tiltArray hk hu n q
  let line := fun i => bil (h i) (liftR (vec (b i))-q i)
  have he : heatLog t (T-Y) = heatLog t (T-X) -
      (t:ℂ)/2 * (∑ e, gram (adjoint c h e) (adjoint c h e)) + ∑ i, line i := by
    have hs : T-Y = T-X - (t:ℂ) • adjoint c h := by rw [hY]; unfold h; abel
    rw [hs,heat_translation ht,map_sub,hX,hb]
    rfl
  have hw : (∏ i, (W κ n (b i):ℂ)) = (∏ i, amplitude hk hu n (q i)/n) *
      (∏ i, (1 + globalError hk hu n (b i) (q i))) *
      Complex.exp ((∑ i, -legendre hk hu n (q i)) - ∑ i, line i) := by
    rw [← prod_mul_distrib,← sum_sub_distrib,Complex.exp_sum,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => atom_factor hk hu hn (b i) (q i) (hq i)
  rw [hw,heat,heat,he,scalarFactor]
  dsimp only [h]
  have eq (a b c d u v : ℂ) :
      Complex.exp (a-b+c) * (u*v*Complex.exp (d-c)) =
        u * Complex.exp (d-b) * (Complex.exp a*v) := by
    rw [mul_left_comm,← Complex.exp_add,show a-b+c+(d-c) = d-b+a by ring,Complex.exp_add]
    ring
  exact eq _ _ _ _ _ _

/-- The second equation of (center) follows from the fixed point. -/
theorem recentered_curl (t : ℝ) (c : F → E → ℝ) (Y : E → CV) (q : F → CV)
    (hq : q = incidence c Y - faceMatrix t c (tiltArray hk hu n q)) :
    incidence c (Y - (t:ℂ) • adjoint c (tiltArray hk hu n q)) = q := by
  rw [map_sub,map_smul]
  exact hq.symm

end Melting.Upper

import Orientation.Gauge
import Orientation.Smoothing
import Orientation.Rotation

/-! The Gaussian upper bound for reciprocal correlations by a displacement
translation on the sample space, without a choice of representatives. -/
noncomputable section
open MeasureTheory Real
namespace Orientation

def tube (Λ : Region) (U : T → V) (t : ℝ) : Sample Λ :=
  (0,fun x => latticeCoords (t • U x))

def stiffness (Λ : Region) (U : T → V) := ∑ e ∈ edges Λ, P (d U) e ^ 2
def crossTerm (Λ : Region) (U : T → V) (p : Sample Λ) :=
  ∑ e ∈ edges Λ, P (d U) e * P (B (fill Λ 0 p)) e

variable {Λ : Region} {U : T → V}

lemma tube_vertex (hu : ∀ x, x ∉ Λ → U x = 0) (p : Sample Λ) (t : ℝ) (x : T) :
    u (fill Λ 0 (tube Λ U t + p)) x = t • U x + u (fill Λ 0 p) x := by
  have h (z w : V) : cart (z+w) = cart z + cart w := by ext <;> simp [cart] <;> ring
  by_cases hx : x ∈ Λ
  · simp [u,fill,tube,hx,h,cart_latticeCoords]
  · simp [u,fill,hx,hu x hx]

lemma tube_slip (U : T → V) (p : Sample Λ) (t : ℝ) :
    (fill Λ 0 (tube Λ U t + p)).2 = (fill Λ 0 p).2 := by
  simp [tube,fill]

lemma tube_P (hu : ∀ x, x ∉ Λ → U x = 0) (p : Sample Λ) (t : ℝ) (e : Edge) :
    P (B (fill Λ 0 (tube Λ U t + p))) e =
    t * P (d U) e + P (B (fill Λ 0 p)) e := by
  simp only [P,B,d,tube_vertex hu,tube_slip]
  simp [dot]
  ring

lemma tube_elastic (hu : ∀ x, x ∉ Λ → U x = 0) (p : Sample Λ) (t : ℝ) :
    elastic Λ 0 0 (fill Λ 0 (tube Λ U t + p)) =
      elastic Λ 0 0 (fill Λ 0 p) + t*crossTerm Λ U p + t^2 * stiffness Λ U / 2 := by
  unfold elastic crossTerm stiffness
  simp only [tube_P hu, Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

lemma tube_weight (hu : ∀ x, x ∉ Λ → U x = 0) (w : Core) (β b : ℝ) (p : Sample Λ) (t : ℝ) :
    exp (-b*t^2) * density Λ w β 0 0 0 (tube Λ U t + p) =
      density Λ w β 0 0 0 p * exp (-(b+β*stiffness Λ U/2)*t^2 + (-β*crossTerm Λ U p)*t) := by
  have hq : cores Λ w (fill Λ 0 (tube Λ U t+p)) = cores Λ w (fill Λ 0 p) := by
    simp only [cores,q,tube_slip]
  unfold density weight
  by_cases h : cores Λ w (fill Λ 0 p) = ⊤
  · simp [h,hq.trans h]
  · have hh := mt (Eq.trans hq.symm) h
    simp only [h,hh,↓reduceIte]
    rw [hq,← exp_add,← exp_add,tube_elastic hu]
    congr 1
    ring

theorem variational_upper {w₀ β : ℝ} {w : Core} (hw : admissibleCore w₀ w) (hb : 0 < β)
    (hu : ∀ x, x ∉ Λ → U x = 0) (x y : T) {v : V} (hv : reciprocal v) (b : ℝ) (hb' : 0 < b) :
    gibbs Λ w β (position v x y) ≤
      exp (-(dot v (U x - U y)^2)/(4*(b+β*stiffness Λ U/2))) := by
  let ρ := density Λ w β 0 0 0
  let F := fun p : Sample Λ => ρ p * position v x y (fill Λ 0 p)
  let φ := fun p : Sample Λ => dot v (u (fill Λ 0 p) x - u (fill Λ 0 p) y)
  let l := dot v (U x - U y)
  have he (m : SiteShift Λ) (p : Sample Λ) : ρ (gauge Λ m + p) = ρ p :=
    gauge_density w β 0 0 m p
  have hF (m : SiteShift Λ) (p : Sample Λ) : F (gauge Λ m + p) = F p := by
    unfold F
    rw [he,gauge_position hv]
  have hpos : 0 ≤ stiffness Λ U := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : SFinite (reference Λ) := by unfold reference; infer_instance
  have ht0 : tube Λ U 0 = 0 := by ext <;> simp [tube,latticeCoords]
  refine smooth_bound (reference Λ) (fun t p => ρ (tube Λ U t + p)) φ
    (fun p => -β*crossTerm Λ U p) l b (b+β*stiffness Λ U/2) (mass Λ w β 0 0 0)
    (∫ p, F p ∂reference Λ) hb' (by positivity) (mass_pos Λ 0 0 0 hw hb (vacuum_allowed hw))
    ?_ ?_ (fun _ _ => density_nonneg _ _ _ _ _ _ _)
    (fun t => shift_integrable ρ he _ (integrable_density Λ 0 0 0 hw hb))
    (fun t => shift_integral ρ he (tube Λ U t)) ?_ (fun t p => by rw [ht0,zero_add]; exact tube_weight hu w β b p t)
  · apply (measurable_density Λ 0 0 0 w β).comp
      (f := fun p : ℝ × Sample Λ => tube Λ U p.1 + p.2)
    apply Measurable.prodMk
    · simpa [tube] using (show Measurable (fun p : ℝ × Sample Λ => p.2.1) from measurable_snd.fst)
    · apply Measurable.of_eval
      intro i
      simp only [tube,Pi.add_apply,latticeCoords]
      fun_prop
  · have hh (z : T) : Measurable fun p => u (fill Λ 0 p) z := by
      simp only [u,fill,cart]
      split <;> fun_prop
    unfold φ dot
    exact (measurable_const.mul ((hh x).sub (hh y)).fst).add
      (measurable_const.mul ((hh x).sub (hh y)).snd)
  · intro t
    apply Eq.trans _ (shift_integral F hF (tube Λ U t))
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro p
    unfold F position
    dsimp only
    rw [tube_vertex hu,tube_vertex hu]
    have h : l*t + φ p = dot v ((t • U x + u (fill Λ 0 p) x) - (t • U y + u (fill Λ 0 p) y)) := by
      simp [l,φ,dot]
      ring
    rw [h]

end Orientation

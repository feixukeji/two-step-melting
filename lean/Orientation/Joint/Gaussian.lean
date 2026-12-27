import Orientation.Joint.Kernel

/-! Integrating the elastic factors one bond at a time. -/
noncomputable section
open Real MeasureTheory
namespace Orientation.Joint

def bell (b a t : ℝ) := exp (-b * (t-a)^2)

private lemma re_phase (r s : ℝ) : (Complex.exp ((r:ℂ) + s*Complex.I)).re = exp r * cos s := by
  rw [Complex.exp_re]; simp

lemma bell_wave {b : ℝ} (hb : 0 < b) (a x y : ℝ) :
    Integrable (fun t => bell b a t * cos (y+t*x)) ∧
    (∫ t, bell b a t * cos (y+t*x)) =
      (∫ t, exp (-b*t^2)) * exp (-(x^2)/(4*b)) * cos (y + a*x) := by
  let c : ℂ := 2*b*a + x*Complex.I
  let d : ℂ := -(b:ℂ)*a^2 + y*Complex.I
  let f (t : ℝ) := Complex.exp (-(b:ℂ)*t^2 + c*t + d)
  have he (t : ℝ) : (f t).re = bell b a t * cos (y+t*x) := by
    rw [show f t = Complex.exp (((-b*(t-a)^2:ℝ):ℂ) + ((y+t*x:ℝ):ℂ)*Complex.I) by
      unfold f c d; push_cast; congr 1; ring,re_phase]
    rfl
  have hn : (-(b:ℂ)).re < 0 := by simpa
  have hi : Integrable f := integrable_cexp_quadratic' hn c d
  have hr := integral_re hi
  simp only [RCLike.re_to_complex,he] at hr
  refine ⟨by simpa only [RCLike.re_to_complex,he] using hi.re,?_⟩
  have h₀ : (↑(∫ t : ℝ, exp (-b*t^2)) : ℂ) = (↑π / -(-(b:ℂ))) ^ (1/2:ℂ) := by
    simpa using (show (↑(∫ t : ℝ, exp (-b*t^2)) : ℂ) =
        (↑π / -(-(b:ℂ))) ^ (1/2:ℂ) * Complex.exp (0 - (0:ℂ)^2/(4*(-b:ℂ))) by
      rw [← integral_cexp_quadratic hn 0 0,← integral_complex_ofReal]
      simp)
  rw [hr]
  unfold f
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [integral_cexp_quadratic hn,← h₀,
    show d - c^2/(4*(-b:ℂ)) =
      ((-(x^2)/(4*b) : ℝ):ℂ) + ((y+a*x:ℝ):ℂ)*Complex.I by
        unfold d c; push_cast; field_simp
        linear_combination (x:ℂ)^2 * Complex.I_sq,
    Complex.re_ofReal_mul,re_phase]
  simp [mul_assoc]

lemma bell_integrable {b : ℝ} (hb : 0 < b) (a : ℝ) : Integrable (bell b a) := by
  simpa using (bell_wave hb a 0 0).1

variable {ι : Type} [Fintype ι] {k : ι → ι → ℝ} {u : ι → ℝ} {r : ℝ}

theorem Compare.bond (h : Compare k u r) {β : ℝ} (hb : 0 < β) (p : ι → ℝ) (s : ℝ) :
    Compare (fun i j => k i j * exp (-β * (p i - p j)^2 / 2))
      (u + s • p) (r + s^2/(2*β)) := by
  let b := 1/(2*β)
  have hpos : 0 < b := by unfold b; positivity
  apply h.integrate p volume (fun a => bell b (a*s)) (∫ t : ℝ, exp (-b*t^2))
  · rw [integral_gaussian]
    positivity
  · exact fun _ => bell_integrable hpos _
  · exact fun _ _ => exp_pos _
  · intro t
    unfold bell b
    rw [← exp_add,pow_two,← exp_add,← exp_add]
    exact (congrArg exp (by ring)).le
  · intro a i j y
    rw [(bell_wave hpos _ _ _).2]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [show -( (p i - p j)^2)/(4*b) = -β * (p i - p j)^2 / 2 by
          unfold b; field_simp; ring,
        show a*s*(p i - p j) = a*(s*p i) - a*(s*p j) by ring]

theorem Compare.bonds {α : Type} (h : Compare k u r) {β : ℝ} (hb : 0 < β)
    (D : Finset α) (p : α → ι → ℝ) (s : α → ℝ) :
    Compare (fun i j => k i j * exp (-β * (∑ e ∈ D, (p e i - p e j)^2) / 2))
      (u + ∑ e ∈ D, s e • p e) (r + (∑ e ∈ D, s e^2)/(2*β)) := by
  classical
  induction D using Finset.induction_on with
  | empty => simpa using h
  | @insert e D he ih =>
    have H := ih.bond hb (p e) (s e)
    simp only [Finset.sum_insert he, mul_add,add_div,exp_add]
    rw [add_comm (s e • p e),← add_assoc,add_comm (s e ^ 2 / _),← add_assoc]
    convert H using 1
    funext i j
    ring

end Orientation.Joint

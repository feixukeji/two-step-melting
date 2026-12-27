import Orientation.Rigidity
import Mathlib.MeasureTheory.Function.Floor

/-! The additive rotation symmetry, expressed using cell representatives. -/
noncomputable section
open MeasureTheory Real
namespace Orientation

lemma cart_latticeCoords (x : V) : cart (latticeCoords x) = x := by
  have h : (√3:ℝ) ≠ 0 := by positivity
  ext <;> simp [cart,latticeCoords] <;> field_simp; ring

lemma u_rotate (t : ℝ) (s : State) (x : T) :
    u (rotate t s) x = u s x + t • J (lat x) - lat (winding t s x) := by
  have he (v w z : V) : cart (v+w-z) = cart v + cart w - cart z := by
    ext <;> simp [cart]; all_goals ring
  unfold u rotate
  dsimp only
  rw [he,cart_latticeCoords]
  rfl

theorem B_rotate (t : ℝ) (s : State) (e : Edge) :
    B (rotate t s) e = B s e + t • J (dir e) := by
  unfold B d dir
  rw [u_rotate,u_rotate,lat_sub]
  simp only [rotate,lat_sub]
  ext <;> simp [J] <;> ring

lemma P_rotate (t : ℝ) (s : State) (e : Edge) :
    P (B (rotate t s)) e = P (B s) e := by
  simp [P,B_rotate,J,dot]
  ring

lemma q_rotate (t : ℝ) (s : State) (f : Face) : q (rotate t s) f = q s f := by
  obtain ⟨x,c⟩ := f
  cases c <;> simp [q,curl,rotate,head,tail,add_right_comm x a b] <;> abel

lemma allowed_rotate {w : Core} {s : State} (hs : allowed w s) (t : ℝ) :
    allowed w (rotate t s) := by
  refine ⟨fun x => ?_,fun f => by rw [q_rotate]; exact hs.2 f⟩
  let v := s.1 x + latticeCoords (t • J (lat x))
  exact ⟨⟨Int.fract_nonneg v.1,Int.fract_lt_one v.1⟩,⟨Int.fract_nonneg v.2,Int.fract_lt_one v.2⟩⟩

lemma weight_rotate (Λ : Region) (w : Core) (β : ℝ) (F : Strain) (r t : ℝ) (s : State) :
    weight Λ w β F r (rotate t s) = weight Λ w β F r s := by
  let W := fun (k : ENNReal) (u : ℝ) => if k = ⊤ then (0:ℝ) else exp (-β * (u+k.toReal))
  change W (cores Λ w (rotate t s)) (elastic Λ F r (rotate t s)) = W (cores Λ w s) (elastic Λ F r s)
  congr 1
  · simp [cores,q_rotate]
  · simp [elastic,P_rotate]

lemma star_card (x : T) : (starEdges x).card = 6 := by
  have ha : a ≠ 0 := by simp [a]
  have hb : b ≠ 0 := by simp [b]
  have hab : a ≠ b := by simp [a,b]
  have h₃ : x ≠ x-a := by simpa [eq_sub_iff_add_eq] using ha
  have h₄ : x ≠ x-b := by simpa [eq_sub_iff_add_eq] using hb
  have h₅ : x-a ≠ x-b := by simpa using hab
  simp [starEdges,h₃,h₄,h₅]

theorem omega_rotate (x : T) (t : ℝ) (s : State) :
    omega x (rotate t s) = omega x s + t := by
  have he (e : Edge) : dot (J (dir e)) (B (rotate t s) e) =
      dot (J (dir e)) (B s e) + t := by
    rw [B_rotate]
    have h := dir_unit e
    unfold sq dot at h
    simp only [dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linarith only [congrArg (fun z => t*z) h]
  simp only [omega,he,Finset.sum_add_distrib,Finset.sum_const,star_card,nsmul_eq_mul]
  push_cast
  ring

lemma measurable_rotate (t : ℝ) : Measurable (rotate t) := by
  have hw (x : T) : Measurable (fun s : State => winding t s x) := by
    unfold winding
    fun_prop
  have hcast : Measurable (fun z : T => ((z.1:ℝ),(z.2:ℝ))) := measurable_of_countable _
  unfold rotate
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro x
    apply Measurable.sub
    · fun_prop
    · exact hcast.comp (hw x)
  · apply Measurable.of_eval
    intro e
    exact ((measurable_pi_apply e).comp measurable_snd).sub ((hw _).sub (hw _))

lemma measurable_orient (x : T) : Measurable (orient₁ x) := by
  have hm (e : Edge) : Measurable fun s : State => lat (s.2 e) :=
    (measurable_of_countable lat).comp ((measurable_pi_apply e).comp measurable_snd)
  have hv (y : T) : Measurable fun s : State => u s y := by
    unfold u cart
    fun_prop
  have hd (e : Edge) : Measurable fun s : State => B s e :=
    ((hv _).sub (hv _)).sub (hm e)
  unfold orient₁ omega dot
  fun_prop

theorem breaks_rotation {μ : Measure State} (h : 0 < ∫ s, orient₁ 0 s ∂μ) :
    μ.map (rotate (π/6)) ≠ μ := by
  have he (s : State) : orient₁ 0 (rotate (π/6) s) = -orient₁ 0 s := by
    rw [orient₁,omega_rotate,show 6*(omega 0 s + π/6) = 6*omega 0 s + π by ring,cos_add_pi]
    rfl
  intro hfix
  have hi := integral_map ((measurable_rotate (π/6)).aemeasurable (μ := μ))
    (measurable_orient 0).aestronglyMeasurable
  simp_rw [he] at hi
  rw [hfix,integral_neg] at hi
  linarith

end Orientation

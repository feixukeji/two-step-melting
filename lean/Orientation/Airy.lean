import Orientation.Stokes

/-! Discrete Airy stresses, including the shared-edge identity on both shapes. -/
noncomputable section
open Function Real
namespace Orientation

def planeGrad (r s : ℝ) : V := (r,(2*s-r)/√3)
def affineGrad (χ : T → ℝ) (f : Face) : V :=
  let x := f.1
  if f.2 then planeGrad (χ (x+a) - χ x) (χ (x+b) - χ x)
  else planeGrad (χ (x+a+b) - χ (x+b)) (χ (x+a+b) - χ (x+a))

def airyField (χ : T → ℝ) (f : Face) := J (affineGrad χ f)
def airyStress (χ : T → ℝ) (e : Edge) := dot (dir e) (dual (airyField χ) e)

lemma dir_sq (e : Edge) : sq (dir e) = 1 := by
  have h := dir_unit e
  simpa [sq,dot,J,add_comm] using h

lemma tangent (χ : T → ℝ) (e : Edge) :
    dot (dir e) (affineGrad χ (leftFace e)) = dot (dir e) (affineGrad χ (rightFace e)) := by
  have hp : (√3:ℝ) ≠ 0 := by positivity
  obtain ⟨x,j⟩ := e
  fin_cases j
  · simp [affineGrad,leftFace,rightFace,dot,planeGrad,add_right_comm (x-b) a b]
  · simp [affineGrad,leftFace,rightFace,dot,planeGrad]
    field_simp
    ring
  · simp [affineGrad,leftFace,rightFace,dot,planeGrad]
    field_simp
    ring

lemma orthogonal_projection (v w : V) :
    dot v w • v + dot (J v) w • J v = sq v • w := by
  ext <;> simp [dot,J,sq] <;> ring

theorem airy_identity (χ : T → ℝ) (e : Edge) :
    dual (airyField χ) e = airyStress χ e • dir e := by
  have hd : dual (airyField χ) e =
      J (affineGrad χ (leftFace e)) - J (affineGrad χ (rightFace e)) := by
    obtain ⟨x,j⟩ := e
    fin_cases j <;> simp [airyField,dual,leftFace,rightFace]
  have hz : dot (J (dir e)) (dual (airyField χ) e) = 0 := by
    rw [hd]
    have h := tangent χ e
    simp only [dot,J,Prod.fst_sub,Prod.snd_sub] at h ⊢
    linarith
  have hp := orthogonal_projection (dir e) (dual (airyField χ) e)
  rw [hz,zero_smul,add_zero,dir_sq,one_smul] at hp
  exact hp.symm

theorem stress_pairing (φ : Face → V) (τ : Edge → ℝ)
    (hτ : ∀ e, dual φ e = τ e • dir e)
    (X : Edge → V) (hX : HasFiniteSupport X) (q' : Face → V)
    (hq : ∀ f, curl X f = -q' f) :
    ∑ᶠ f, dot (φ f) (q' f) = -∑ᶠ e, τ e * P X e := by
  have he (e : Edge) : dot (dual φ e) (X e) = τ e * P X e := by
    rw [hτ]
    simp [P,dot]
    ring
  have hf (f : Face) : dot (φ f) (curl X f) = -dot (φ f) (q' f) := by
    rw [hq]
    simp [dot]
    ring
  have h := adjoint φ hX
  simp_rw [he,hf] at h
  rw [finsum_neg_distrib] at h
  exact neg_eq_iff_eq_neg.mp h

theorem airy_pairing (χ : T → ℝ) (X : Edge → V) (hX : HasFiniteSupport X)
    (q' : Face → V) (hq : ∀ f, curl X f = -q' f) :
    ∑ᶠ f, dot (airyField χ f) (q' f) = -∑ᶠ e, airyStress χ e * P X e :=
  stress_pairing _ _ (airy_identity χ) X hX q' hq

end Orientation

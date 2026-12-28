import Melting.Fine.Lower.Green
import Melting.Fine.Free

/-! Fixed-cost lower bound for the sixfold angular correlation. -/
noncomputable section
open Orientation Real
namespace Melting.Fine
namespace Lower
open Upper.Block

def insertion (Λ : Region) (x y : T) : BondArray Λ →ₗ[ℝ] ℝ :=
  (spin x - spin y).comp (extendB Λ)

lemma insertion_eq (Λ : Region) (x y : T) (z : Sample Λ) :
    insertion Λ x y (bondsAt Λ z) = omega x (state Λ z) - omega y (state Λ z) := by
  simp [insertion,extendB_bonds,spin_apply,state,omega,sampleB]

lemma insertion_bound {w β : ℝ} (hw : 0 < w) (hb : 0 < β) (Λ : Region) (x y : T) :
    FormBound w β Λ (insertion Λ x y) (M w β (radius x y)) := by
  intro X
  have h : Supported Λ (extendB Λ X) := fun e he => by simp [extendB_apply,he]
  exact spin_bound h hw hb x y

def prefactor (w β : ℝ) := exp (-9 * cost (lead w) (loss w) / (mass * β))

lemma exponent {w β : ℝ} (hw : 0 < w) (hb : 0 < β) (x y : T) :
    prefactor w β * (2+radius x y)^(-eta₀ w β) =
      exp (-(M w β (radius x y)/4)*6^2) := by
  have hr : 0 ≤ radius x y := sqrt_nonneg _
  have ha := area_pos
  rw [prefactor,rpow_def_of_pos (by positivity : 0 < 2+radius x y),← exp_add,M,eta₀,mass,
    show (lead w)^2 = 2/w from sq_sqrt (by positivity)]
  congr 1
  field_simp
  ring

end Lower

theorem six_lower : ∀ w β : ℝ, 0 < w → 0 < β → SixLower w β := by
  intro w β hw hb
  refine ⟨Lower.prefactor w β,exp_pos _,?_⟩
  intro Λ _ x y
  rw [Lower.exponent hw hb]
  exact free_cos hw hb (fun z => omega x z - omega y z)
    ((Controlled.rotation x).sub (Controlled.rotation y))
    (Lower.insertion Λ x y) (Lower.insertion_eq Λ x y) (Lower.M_nonneg w hb x y)
    (Lower.insertion_bound hw hb Λ x y) 6

end Melting.Fine

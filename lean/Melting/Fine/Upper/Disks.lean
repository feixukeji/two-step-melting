import Melting.Fine.Upper.Energy
import Melting.Fine.Upper.Source

/-! Two disjoint disks, contained in the volume by bulk clearance.
The exponent θ is chosen after fixing the temperature. -/
noncomputable section
open Orientation Real Finset
open Melting.Hot (radius_triangle radius_bond)
open Melting.Fine.Lower (area_pos area_sq)
namespace Melting.Fine.Upper

def shape (x y : T) (h R l : ℝ) (z : T) :=
  l*(height x h R z-height y h R z)
def level (x y : T) := log (2+radius x y)
def amplitude (w β : ℝ) := 3/(π*area*w*β)

variable {θ h R s l w β δ : ℝ} {Λ : Region} {x y : T}

lemma shape_grad (x y : T) (R : ℝ) (hh : 0 < h) (hl : 0 < l) (e : Edge) :
    |grad (shape x y h R l) e| ≤ 2*l/h := by
  have he : grad (shape x y h R l) e =
      l*(grad (height x h R) e - grad (height y h R) e) := by unfold shape grad; ring
  rw [he,abs_mul,abs_of_pos hl]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (height_grad hh x R e) (height_grad hh y R e))) hl.le).trans_eq (by ring)

lemma edge_near (hr : 0 < R) (z : T) (e : Edge)
    (hn : grad (height z h R) e ≠ 0) : radius z (tail e) ≤ R+1 := by
  by_contra! hh
  have ht : R ≤ radius z (head e) := by
    linarith [radius_triangle z (head e) (tail e),(radius_bond e).1]
  apply hn
  rw [grad,height_out hr ht,height_out hr (by linarith : R ≤ radius z (tail e)),sub_zero]

lemma shape_energy (H : Scale θ h R s) (L : 4*R ≤ radius x y) (Λ : Region) (l : ℝ) :
    dirichlet Λ (shape x y h R l) ≤ 2*l^2*((3*π/area*loss θ)*s) := by
  have ht (e : Edge) : grad (height x h R) e = 0 ∨ grad (height y h R) e = 0 := by
    by_contra! hn
    have h₁ := edge_near H.rp x e hn.1
    have h₂ := edge_near H.rp y e hn.2
    rw [radius_symm] at h₂
    linarith only [H.inner,H.outer,L,h₁,h₂,radius_triangle x (tail e) y]
  calc
    _ = l^2 * (dirichlet Λ (height x h R)+dirichlet Λ (height y h R)) := by
      unfold dirichlet
      rw [← sum_add_distrib,mul_sum]
      apply sum_congr rfl
      intro e _
      have he : grad (shape x y h R l) e =
          l*(grad (height x h R) e - grad (height y h R) e) := by unfold shape grad; ring
      rw [he]
      rcases ht e with h|h <;> rw [h] <;> ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add (H.energy Λ x) (H.energy Λ y))
      (sq_nonneg l)).trans_eq (by ring)

lemma center_height (H : Scale θ h R s) (z : T) :
    height z h R z = log R - log h := by
  have ht := H.hp
  rw [height,show radius z z = 0 by simp [radius],max_eq_left ht.le,
    max_eq_right (sub_nonneg.mpr (log_le_log ht H.outer))]

lemma center_gain (hw : 0 < w) (H : Scale θ h R s) (L : 4*R ≤ radius x y)
    (hx : x ∈ Λ) (hy : y ∈ Λ) (hl : 0 < l) (hg : 2*l/h ≤ 1) :
    |gain Λ (source x y) (turn w (shape x y h R l)) - 12*l*(log R-log h)| ≤ 336 := by
  have ht (e) := (shape_grad x y R H.hp hl e).trans hg
  have h₁ := abs_le.mp (score_approx hw ht x)
  have h₂ := abs_le.mp (score_approx hw ht y)
  have hx' : shape x y h R l x = l*(log R-log h) := by
    rw [shape,center_height H,height_out H.rp (by rw [radius_symm]; linarith [H.rp] :
      R ≤ radius y x),sub_zero]
  have hy' : shape x y h R l y = l*(0-(log R-log h)) := by
    rw [shape,center_height H,height_out H.rp (by linarith [H.rp] : R ≤ radius x y)]
  rw [hx'] at h₁
  rw [hy'] at h₂
  rw [source_gain hx hy,abs_le]
  constructor <;> linarith

structure Ready (θ h R s l δ r : ℝ) : Prop extends Scale θ h R s where
  fit : 4*R ≤ δ*r
  field : 2*l/h ≤ 1
  smallGrad : (24*l*s+672) * (24*π*(2*l/h)) ≤ 1
  logs : log R-log h = (1-2*θ)*s

theorem eventually_ready (hd : Valid δ) (hl : 0 < l) (ht : 0 < θ) (ht' : θ < 1/4) :
    ∃ S : ℝ, 0 < S ∧ ∀ x y, 1 ≤ radius x y → S ≤ level x y →
      ∃ h R, Ready θ h R (level x y) l δ (radius x y) := by
  let C := 4 + 12/θ + 12/δ + 2*l + (24*l+672)*(24*π*(2*l))
  have hd' := hd.1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨max 1 (4*C/θ^2),by positivity,?_⟩
  intro x y hr hs
  let s := level x y
  let h := exp (θ*s)
  let R := exp ((1-θ)*s)
  have hs' : 1 ≤ s := (le_max_left _ _).trans hs
  have hp : 0 < s := by linarith
  have h₀ : C*s ≤ h := by
    have he := (div_le_iff₀ (sq_pos_of_pos ht)).mp ((le_max_right _ _).trans hs)
    have ht' := add_one_le_exp (θ*s/2)
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ θ*s/2+1) ht' 2
    rw [← exp_nat_mul,show (↑(2:ℕ):ℝ)*(θ*s/2) = θ*s by push_cast; ring] at hh
    unfold h
    linarith only [hh,mul_le_mul_of_nonneg_right he hp.le,mul_pos ht hp]
  have hh : C ≤ h := (le_mul_of_one_le_right hc.le hs').trans h₀
  have h₁ : 4 ≤ h ∧ 12/θ ≤ h ∧ 12/δ ≤ h ∧ 2*l ≤ h ∧ (24*l+672)*(24*π*(2*l)) ≤ C := by
    have he : 0 ≤ (24*l+672)*(24*π*(2*l)) := by positivity
    unfold C at *
    refine ⟨?_,?_,?_,?_,?_⟩ <;>
      linarith only [he,hh,hl,show 0 < 12/θ by positivity,show 0 < 12/δ by positivity]
  obtain ⟨ha,hb,hc',hf,hu⟩ := h₁
  have hb' : 12 ≤ θ*h := by rw [mul_comm]; exact (div_le_iff₀ ht).mp hb
  have he : R*h = exp s := by
    unfold R h
    rw [← exp_add]; congr 1; ring
  have hp' : 0 < R := exp_pos _
  have hfit : 4*R ≤ δ*radius x y := by
    have ht₁ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd').mp hc') hp'.le
    have he' : R*h = 2+radius x y := he.trans (exp_log (by linarith))
    rw [← mul_assoc,he',mul_comm (2+_)] at ht₁
    linarith only [ht₁,mul_le_mul_of_nonneg_left hr hd'.le]
  refine ⟨h,R,⟨⟨ht,ht',ha,hb',exp_monotone (by nlinarith),he.le,hp.le⟩,hfit,
    (div_le_one (exp_pos _)).mpr hf,?_,?_⟩⟩
  · rw [← mul_div_assoc,← mul_div_assoc,div_le_one (exp_pos _)]
    apply le_trans _ h₀
    apply le_trans _ (mul_le_mul_of_nonneg_right hu hp.le)
    rw [mul_right_comm (24*l+672) _ s]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  · unfold h R; rw [log_exp,log_exp]; ring

end Melting.Fine.Upper

import Melting.Fine.Scalar.Slow

/-! On centered finite-range inputs the covariance acts, up to an
arbitrarily small mean-square error, by a local translation invariant
operator. Multiplication by a long wave commutes with that action. -/
noncomputable section
open Orientation Real Finset Filter
open scoped RealInnerProductSpace Classical
namespace Melting.Fine.Scalar
variable {n m d : ℕ} {B C : ℝ} {F G H : Family} {a : Point → T → ℝ}

def comm (D : Ops) (a : Point → T → ℝ) (F : Family) :=
  act D (act (wave a) F) - act (wave a) (act D F)

lemma comm_add (D : Ops) (a : Point → T → ℝ) (F G : Family) :
    comm D a (F+G) = comm D a F + comm D a G := by
  simp only [comm,act_add,add_sub_add_comm]

lemma comm_dist {D : Ops} (hd : Nonexpanding D) (ha : Slow a) (F G : Family) (s : Point) :
    rms (comm D a F s - comm D a G s) ≤ 2*rms (F s-G s) := by
  simp only [comm,Pi.sub_apply]
  rw [sub_sub_sub_comm,two_mul]
  exact (rms_sub _ _).trans (add_le_add
    ((hd.dist _ _ _).trans (ha.contract.dist _ _ _))
    ((ha.contract.dist _ _ _).trans (hd.dist _ _ _)))

lemma near_closure (h : ∀ ε : ℝ, 0 < ε → ∃ F' G' : Family, Near F' G' ∧
    ∀ᶠ s in bulk, rms (F s-F' s)+rms (G s-G' s) ≤ ε) : Near F G := by
  intro ε he
  obtain ⟨F',G',ht,hh⟩ := h _ (half_pos he)
  filter_upwards [ht _ (half_pos he),hh] with s h₁ h₂
  linarith only [h₁,h₂,rms_triangle (F s) (F' s) (G s),rms_triangle (F' s) (G' s) (G s),
    rms_symm (G' s) (G s)]

lemma stencil.restricted {D : Output n →ₗ[ℝ] Output n} (h : stencil d D) :
    stencil d (restrictDeep d ∘ D) := by
  intro x y hx hy X Y he i
  rw [Function.comp_apply,Function.comp_apply,restrict_in (i := (x,i)) hx,
    restrict_in (i := (y,i)) hy,h _ _ hx hy _ _ he]

lemma stencil.comm {D : Operators} (hd : ∀ n, stencil d (D n))
    (hr : ∀ n (i : Index n), Deep d i.1 → ‖row (D n) i‖ ≤ C)
    (hc : 0 ≤ C) (hb : 0 ≤ B) (hF : ∀ᶠ s in bulk, ∀ ω, Uniform B (F s ω))
    (ha : Slow a) :
    Near (fun s => restrictDeep d ∘ D s.2.1 ∘ act (wave a) F s)
      (act (wave a) (fun s => restrictDeep d ∘ D s.2.1 ∘ F s)) := by
  intro ε he
  obtain ⟨δ,hδ,_,h⟩ := choose_small (6*C*√(volumeBound d)*B) he
  filter_upwards [hF,ha.small d δ hδ] with s hs ht
  apply le_trans _ h
  rw [show 6*C*√(volumeBound d)*B*δ = 6*(C*(√(volumeBound d)*(δ*B))) by ring]
  apply rms_uniform (by positivity)
  intro ω i
  change |(restrictDeep d (D _ (mult (a s) _ (F s ω))) -
    mult (a s) _ (restrictDeep d (D _ (F s ω)))) i| ≤ _
  rw [PiLp.sub_apply,mult_apply]
  by_cases hi : Deep d i.1
  · rw [restrict_in hi,restrict_in hi]
    exact ((hd _).error hδ.le ht i hi (F s ω) hb (hs ω)).trans
      (mul_le_mul_of_nonneg_right (hr _ i hi) (by positivity))
  rw [restrict_out hi,restrict_out hi,mul_zero,sub_zero,abs_zero]; positivity

structure Approximable (D : Ops) : Prop where
  contract : Nonexpanding D
  rows : ∀ δ : ℝ, 0 < δ → ∃ d, ∃ R : Operators, (∀ n, stencil d (R n)) ∧
    ∀ s x, Deep d x → ∀ i, ‖row (D s) (x,i) - row (R s.2.1) (x,i)‖ ≤ δ

namespace Approximable
def accurate (n m d l : ℕ) (B ε : ℝ) (D R : Output n →ₗ[ℝ] Output n) :=
  ∀ X : Field n m, Centered d B X → rms (D ∘ X - restrictDeep l ∘ R ∘ X) ≤ ε

variable {D : Ops} (hD : Approximable D)
include hD

theorem approx (hb : 0 ≤ B) (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ l, ∃ R : Operators, (∀ n, stencil l (R n)) ∧
      (∀ n (i : Index n), Deep l i.1 → ‖row (R n) i‖ ≤ 2) ∧
      (∀ s : Point, ∀ v : Output s.2.1, Uniform B v →
        Uniform (2*(√(volumeBound l)*B)) (restrictDeep l (R s.2.1 v))) ∧
      ∀ᶠ (s : Point) in bulk, accurate s.2.1 s.2.2 d l B ε (D s) (R s.2.1) := by
  obtain ⟨δ,hδ,hu,hh⟩ := choose_small (6*varianceScale d B) (half_pos he)
  obtain ⟨l,R,hr,h⟩ := hD.rows _ hδ
  refine ⟨l,R,hr,?_,fun s _ hv => stencil.uniform (hD.contract s) (hr _) (h s) hu _ hb hv,?_⟩
  · intro n i hi
    let s : Point := (0,n,0)
    have ht := h s i.1 hi i.2
    have hn := row_norm (hD.contract s) i
    have he' := norm_le_norm_sub_add (row (R n) i) (row (D s) i)
    rw [norm_sub_rev] at he'
    exact he'.trans ((add_le_add (ht.trans hu) hn).trans_eq (by norm_num))
  filter_upwards [eventually_border l (varianceScale d B) (half_pos he)] with s hs
  intro X hx
  apply (stencil.approx (hD.contract s) (h s) hδ.le hs.1 hx).trans
  linarith only [hh,hs.2]

lemma regular (hb : 0 ≤ B)
    (hF : ∀ᶠ s in bulk, Cylinder d B (F s) ∧ Centered d B (F s)) :
    RegularField (act D F) := by
  intro ε he
  obtain ⟨l,R,hr,_,hu,hh⟩ := hD.approx hb d he
  refine ⟨fun s => restrictDeep l ∘ R s.2.1 ∘ F s,⟨l+d,2*(√(volumeBound l)*B),
    by positivity,?_⟩,?_⟩
  · filter_upwards [hF] with s hs
    exact hs.1.transform (hr _).restricted (by positivity) (fun ω => hu s _ (hs.1.bound ω))
  filter_upwards [hF,hh] with s hs ht
  exact ht _ hs.2

lemma centered_comm (hb : 0 ≤ B) (hF : ∀ᶠ s in bulk, Centered d B (F s)) (ha : Slow a) :
    Near (comm D a F) 0 := by
  suffices g : Near (act D (act (wave a) F)) (act (wave a) (act D F)) by
    simpa [comm] using g.sub (Near.refl (act (wave a) (act D F)))
  apply near_closure
  intro ε he
  obtain ⟨l,R,hr,hr',_,hh⟩ := hD.approx hb d (half_pos he)
  refine ⟨_,_,stencil.comm hr hr' (by norm_num) hb (hF.mono fun _ h => h.bound) ha,?_⟩
  filter_upwards [hF,hh] with s hs ht
  have hh₁ := ht (act (wave a) F s) (hs.mult (ha.bound s))
  have hh₂ := ha.contract.dist (act D F) (fun s => restrictDeep l ∘ R s.2.1 ∘ F s) s
  exact (add_le_add hh₁ (hh₂.trans (ht (F s) hs))).trans_eq (add_halves _)
end Approximable

namespace Parameters
variable {w β r : ℝ} (p : Parameters w β r)
def feedback : Ops := fixed fun n => (p.A n).T
lemma approximable : Approximable p.feedback := by
  refine ⟨fun s => (p.A _).contraction,fun δ hd => ?_⟩
  obtain ⟨d,h⟩ := p.T_stencil hd
  choose R hR hr using h
  exact ⟨d,R,hR,fun s => hr s.2.1⟩
end Parameters

end Melting.Fine.Scalar

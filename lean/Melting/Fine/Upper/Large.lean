import Melting.Fine.Upper.Temperature

noncomputable section
open Orientation Real MeasureTheory Finset
open Melting.Upper.Block
open Melting.Fine.Lower (area_pos)
namespace Melting.Fine.Upper

variable {w β ε δ θ h R s : ℝ} {Λ : Region} {x y : T}
lemma action_ge (hw : 0 < w) (hb : 0 < β) (Λ : Region) (H : T → ℝ) :
    1 ≤ action Λ w β H := by
  rw [action,dirichlet]; exact le_add_of_nonneg_right (by positivity)

lemma charge_action (hw : 0 < w) (hb : 0 < β) (he : HotEnough w β ε)
    {H : T → ℝ} (h₀ : ∀ x ∉ Λ, H x = 0)
    (_hs : 0 ≤ s)
    (hd : dirichlet Λ H ≤ 2*amplitude w β ^ 2*((3*π/area*loss θ)*s)) :
    2 * charge Λ (π/rate w β) (toll H) + action Λ w β H ≤
      1 + (1+ε/2)*loss θ * (eta₀ w β * s) := by
  have ht := toll_sum h₀
  have hc : 2 * charge Λ (π/rate w β) (toll H) ≤ β*w/4*(ε/2) * dirichlet Λ H := by
    have ha := activity_pos (π/rate w β)
    have hn : 0 ≤ dirichlet Λ H := sum_nonneg fun _ _ => sq_nonneg _
    apply le_trans _ (mul_le_mul_of_nonneg_right he.pay hn)
    unfold charge penalty
    linarith only [mul_le_mul_of_nonneg_left ht ha.le]
  rw [action,← leading hw hb]
  have hp := he.pos
  linarith only [hc,mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ β*w/4*(1+ε/2))]

def fixed (w β : ℝ) := π/rate w β * 384 + 337

lemma bulk_sites (hd : Valid δ) (h : Bulk δ Λ x y) : x ∈ Λ ∧ y ∈ Λ := by
  have hh := mul_pos hd.1 (zero_lt_one.trans_le h.2.1)
  constructor
  · by_contra hn
    have ht := h.2.2.1 x hn
    simp [radius] at ht
    exact hh.not_ge ht
  · by_contra hn
    have ht := h.2.2.2 y hn
    simp [radius] at ht
    exact hh.not_ge ht

theorem large (hw : 0 < w) (hb : 0 < β) (he : HotEnough w β ε) (hd : Valid δ)
    (ht : (1+ε/2)*loss θ + 4*θ ≤ 1+ε)
    (hbulk : Bulk δ Λ x y) (hr : Ready θ h R (level x y) (amplitude w β) δ (radius x y)) :
    Gα₀ w β 6 Λ x y ≤
      2*exp (fixed w β) * (2+radius x y)^(-(1-ε)*eta₀ w β) := by
  let s := level x y
  let l := amplitude w β
  let H := shape x y h R l
  let U := turn w H
  let F := source x y
  let a := action Λ w β H
  let b := gain Λ F U
  have hl : 0 < l := amplitude_pos hw hb
  have hs : 0 ≤ s := hr.nn
  have hxy : 4*R ≤ radius x y := hr.fit.trans
    (mul_le_of_le_one_left (radius_nn _ _) hd.2)
  have h₀ (z) (hz : z ∉ Λ) : H z = 0 := by
    have h₁ := hbulk.2.2.1 z hz
    have h₂ := hbulk.2.2.2 z hz
    unfold H shape
    rw [height_out hr.rp (by linarith [hr.fit,hr.rp] : R ≤ radius x z),
      height_out hr.rp (by linarith [hr.fit,hr.rp] : R ≤ radius y z),sub_zero,mul_zero]
  obtain ⟨hx,hy⟩ := bulk_sites hd hbulk
  have hgain : |b-12*l*((1-2*θ)*s)| ≤ 336 := by
    rw [show (1-2*θ)*s = _ from hr.logs.symm]
    exact center_gain hw hr.toScale hxy hx hy hl hr.field
  have ha : 1 ≤ a := action_ge hw hb _ _
  have hloc : Local Λ (2*b-2*a) U (toll H) := by
    apply local_turn hw h₀
    intro e
    have ht : 2*b-2*a ≤ 24*l*s+672 := by
      linarith only [ha,(abs_le.mp hgain).2,mul_nonneg (mul_pos hl hr.pos).le hs]
    have hh : ∀ e, |grad H e| ≤ 2*l/h := shape_grad _ _ _ hr.hp hl
    have hp := hr.hp
    exact (mul_le_mul ht (toll_sup (by positivity) hh e)
      (by unfold toll; positivity) (by positivity)).trans hr.smallGrad
  have hcost : 2 * charge Λ (π/rate w β) (toll H) + a ≤
      1 + (1+ε/2)*loss θ * (eta₀ w β * s) :=
    charge_action hw hb he h₀ hs (shape_energy hr.toScale hxy _ _)
  have hprice := mul_le_mul_of_nonneg_left (source_bound Λ x y)
    (show 0 ≤ π/rate w β by linarith [he.scale])
  have hfinal : π/rate w β*normSq (edges Λ) F + 2*charge Λ (π/rate w β) (toll H) +
      a - b ≤ fixed w β + s * (-(1-ε)*eta₀ w β) := by
    have heq : eta₀ w β = 6*l := eta_eq _ _
    have hh := mul_le_mul_of_nonneg_right ht (mul_nonneg (show 0 ≤ eta₀ w β by
      rw [heq]; positivity) hs)
    change π/rate w β*normSq (edges Λ) F ≤ _ at hprice
    rw [heq] at hh hcost
    rw [heq,fixed]
    linarith only [hprice,hcost,hh,(abs_le.mp hgain).1]
  have hu := bound hw hb (dominates hw hb h₀) (rate_pos hw hb) he.scale he.small ha hloc
  unfold F at hu
  simp_rw [test_source hx hy] at hu
  refine hu.trans ?_
  rw [Real.rpow_def_of_pos (by linarith [hbulk.2.1] : 0 < 2+radius x y),mul_assoc,
    ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_monotone hfinal) (by norm_num)

end Melting.Fine.Upper

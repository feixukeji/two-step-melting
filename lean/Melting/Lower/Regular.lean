import Melting.Lower.Label

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

open Orientation.Joint (Jet Slope times affineJet growth growth_pos sep_dist cutoff cutoff_one cutoff_zero
  cutoff_band cutConstant cut_pos Band SmoothOn times_one times_zero err bound_add bound_mul
  fieldOf stressOf onSlope potentialOf stress_flat field_flat stress_bound corners inner_ge inner_ge_real
  jetBound jetBound_pos regionEdges mem_region region_card renewed reserve reserve_pos)
variable [d₀ : Regime]
def r₀ : ℝ := (2:ℝ)^d₀.shift
lemma r₀_ge : 1 ≤ r₀ := one_le_pow₀ (by norm_num)
lemma r₀_pos : 0 < r₀ := zero_lt_one.trans_le r₀_ge
def unitScale : ℝ := if d₀.scalar then r₀ else 1
lemma unit_pos : 0 < unitScale := by unfold unitScale; split; exact r₀_pos; exact one_pos

/-- Simultaneous control of the Hessian and, for scalar tests, the gradient. -/
structure Regular (o : T) (R : ℝ) (u : Jet) (H : ℝ) : Prop where
  smooth : SmoothOn o R u (H / unitScale)
  grad : d₀.scalar = true → ∀ x, dist x o ≤ R → ∀ a, |(u x).2 a| ≤ H * ‖a‖
  diff : d₀.scalar = true → ∀ x y, dist x o ≤ R → dist y o ≤ R →
    |(u y).1 - (u x).1| ≤ H * dist y x

variable {o x : T} {s H : ℝ} {u v : Jet}

lemma Regular.restrict {R r : ℝ} {z : T} (h : Regular o R u H)
    (hs : ∀ x, dist x z ≤ r → dist x o ≤ R)
    (he : ∀ x, dist x z ≤ r → v x = u x) : Regular z r v H := by
  refine ⟨h.smooth.restrict hs he,?_,?_⟩
  · intro hm x hx a
    rw [he x hx]; exact h.grad hm x (hs _ hx) a
  · intro hm x y hx hy
    rw [he x hx,he y hy]; exact h.diff hm _ _ (hs _ hx) (hs _ hy)

def tangentJet (u : Jet) (o : T) :=
  affineJet o (u o).1 (if d₀.scalar then 0 else (u o).2)
def flat (v : Jet) := ∀ o, tangentJet v o = v

lemma flat_affine (o : T) (a : ℝ) (l : Slope) (hl : d₀.scalar = true → l = 0) :
    flat (affineJet o a l) := by
  intro z
  funext x
  have h : (if d₀.scalar then (0:Slope) else l) = l := by split; exact (hl ‹_›).symm; rfl
  simp [tangentJet,affineJet,h]
  ring

lemma flat_zero : flat 0 := by intro z; funext x; simp [affineJet,tangentJet]
lemma flat.const (hv : flat v) (hm : d₀.scalar = true) : (v 0).2 = 0 := by
  simpa [tangentJet,hm,affineJet] using (congrArg Prod.snd (congrFun (hv 0) 0)).symm

lemma flat.affine (hv : flat v) : Orientation.Joint.flat v := by
  rw [← hv 0]
  exact Orientation.Joint.flat_affine _ _ _

lemma flat_tangent (u : Jet) (o : T) : flat (tangentJet u o) :=
  flat_affine _ _ _ (fun h => ite_eq_left h)

def replaceAt (u : Jet) (o : T) (s : ℝ) :=
  u + times (cutoff o s) (tangentJet u o - u)

lemma replace_inner (hs : 0 < s) (h : dist x o ≤ 2*s) :
    replaceAt u o s x = tangentJet u o x := by
  rw [replaceAt,Pi.add_apply,times_one (cutoff_one hs h),Pi.sub_apply]
  abel

lemma replace_out (hs : 0 < s) (h : 4*s ≤ dist x o) : replaceAt u o s x = u x := by
  rw [replaceAt,Pi.add_apply,times_zero (Or.inl (cutoff_zero hs h)),add_zero]

lemma replace_flat (hu : u o = v o) (hx : u x = v x) (hv : flat v) :
    replaceAt u o s x = v x := by
  have ht : tangentJet u o = v := by
    unfold tangentJet; rw [hu]; exact hv o
  rw [replaceAt,Pi.add_apply,times_zero (Or.inr (by rw [Pi.sub_apply,ht,hx,sub_self])),hx,add_zero]

lemma deviation (hs : r₀ ≤ s) (hH : 0 ≤ H) (h : Regular o (8*s) u H) :
    Band o s (tangentJet u o - u) (64*(H/unitScale)) := by
  have hs' := r₀_pos.trans_le hs
  by_cases hm : d₀.scalar = true
  · have hr : 0 < unitScale := unit_pos
    have h₀ : dist o o ≤ 8*s := by rw [dist_self]; positivity
    have hh : H ≤ (H/unitScale)*s := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hr,unitScale,ite_eq_left hm]
      exact mul_le_mul_of_nonneg_left hs hH
    apply Band.of_estimates hs'.le (by positivity)
    · constructor
      · intro x y hx hy
        rw [show err (tangentJet u o - u) x y = -err u x y by
          simp [err,tangentJet,affineJet,hm]; ring,abs_neg]
        exact h.smooth.rem _ _ hx hy
      · intro x y hx hy a
        simp only [Pi.sub_apply,tangentJet,affineJet,Prod.snd_sub,AddMonoidHom.sub_apply]
        rw [sub_sub_sub_cancel_left,abs_sub_comm]
        exact h.smooth.lip _ _ hx hy a
    · intro x hx
      simp only [Pi.sub_apply,tangentJet,affineJet,hm,↓reduceIte,AddMonoidHom.zero_apply,add_zero,Prod.fst_sub]
      rw [abs_sub_comm]
      apply (h.diff hm _ _ h₀ hx).trans
      apply (mul_le_mul hh hx dist_nonneg (hH.trans hh)).trans
      linarith only [show 0 ≤ H/unitScale*s^2 by positivity]
    · intro x hx a
      simp only [Pi.sub_apply,tangentJet,affineJet,hm,↓reduceIte,Prod.snd_sub,AddMonoidHom.neg_apply,
        AddMonoidHom.zero_apply,zero_sub,abs_neg]
      exact (h.grad hm x hx a).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · simpa [tangentJet,Orientation.Joint.tangentJet,hm] using
      Orientation.Joint.deviation hs' (div_nonneg hH unit_pos.le) h.smooth

theorem replace_smooth (hs : r₀ ≤ s) (hH : 0 ≤ H) (h : Regular o (8*s) u H) :
    Regular o (8*s) (replaceAt u o s) (growth*H) := by
  have hs' := r₀_pos.trans_le hs
  have hp := cut_pos
  have hr := unit_pos
  have hc := cutoff_band o hs'
  have h₀ : dist o o ≤ 8*s := by rw [dist_self]; positivity
  have hv (hm : d₀.scalar = true) (x : T) (hx : dist x o ≤ 8*s) :
      |(u o).1 - (u x).1| ≤ H*(8*s) := by
    rw [abs_sub_comm]
    exact (h.diff hm _ _ h₀ hx).trans (mul_le_mul_of_nonneg_left hx hH)
  constructor
  · have hmul := hc.times (deviation hs hH h) hs'.le (by positivity) (by positivity)
    apply (h.smooth.add hmul.toSmoothOn).mono
    unfold growth
    field_simp
    nlinarith [mul_nonneg hp.le hH]
  · intro hm x hx a
    simp only [replaceAt,Pi.add_apply,times,Prod.snd_add,AddMonoidHom.add_apply,
      AddMonoidHom.smul_apply,smul_eq_mul,Pi.sub_apply,Prod.snd_sub,Prod.fst_sub,
      tangentJet,affineJet,hm,↓reduceIte,AddMonoidHom.neg_apply,AddMonoidHom.zero_apply,
      zero_sub,add_zero,mul_neg]
    have hn := bound_add (h.grad hm x hx a) (bound_add
      ((abs_neg _).le.trans (bound_mul (hc.val _ hx) (h.grad hm x hx a)))
      (bound_mul (hv hm x hx) (hc.grad _ hx a)))
    apply hn.trans
    unfold growth
    field_simp
    linarith only [show 0 ≤ cutConstant*H*‖a‖ by positivity]
  · intro hm x y hx hy
    rw [show (replaceAt u o s y).1 - (replaceAt u o s x).1 =
        ((u y).1-(u x).1) + ((cutoff o s x).1 * ((u x).1-(u y).1) +
          ((cutoff o s y).1-(cutoff o s x).1) * ((u o).1-(u y).1)) by
            simp [replaceAt,times,tangentJet,affineJet,hm]; ring]
    apply (bound_add (h.diff hm _ _ hx hy) (bound_add
      (bound_mul (hc.val _ hx) ((abs_sub_comm _ _).le.trans (h.diff hm _ _ hx hy)))
      (bound_mul (hc.diff _ _ hx hy) (hv hm y hy)))).trans
    unfold growth
    field_simp
    linarith only [show 0 ≤ cutConstant*H*dist y x by positivity]

/-- Use the unit constant whenever the enclosed scalar charge is nonzero.
The sign will be absorbed by normalizing the reading. -/
def coreJet (o : T) (l : Option Slope) : Jet :=
  match l with
  | none => fun _ => Orientation.Joint.unitJet
  | some m => affineJet o 0 m

def GoodCore (l : Option Slope) : Prop :=
  ∀ m, l = some m → d₀.scalar = false ∧ ∀ a, |m a| ≤ 2 * ‖a‖

lemma core_flat (o : T) {l : Option Slope} (hl : GoodCore l) : flat (coreJet o l) := by
  cases l with
  | none => intro z; funext x; simp [coreJet,tangentJet,affineJet,Orientation.Joint.unitJet]
  | some m => exact flat_affine _ _ _ (fun h => by simp [(hl m rfl).1] at h)

def initialJet (o : T) (s : ℝ) (l : Option Slope) := times (cutoff o s) (coreJet o l)

theorem initial_smooth (o : T) (hs : r₀ ≤ s) (l : Option Slope) (hl : GoodCore l) :
    Regular o (8*s) (initialJet o s l) (growth/s) := by
  have hp := r₀_pos.trans_le hs
  cases l with
  | some m =>
    obtain ⟨hm,hg⟩ := hl m rfl
    refine ⟨?_,by simp [hm],by simp [hm]⟩
    simpa only [initialJet,Orientation.Joint.initialJet,coreJet,unitScale,hm,Bool.false_eq_true,↓reduceIte,div_one] using
      Orientation.Joint.initial_smooth o hp m hg
  | none =>
    have he : initialJet o s none = cutoff o s := by
      funext x; simp [initialJet,coreJet,times,Orientation.Joint.unitJet]
    rw [he]
    have h := cutoff_band o hp
    have hg : cutConstant ≤ growth := by unfold growth; linarith [cut_pos]
    have hh : cutConstant / s^2 * s ≤ growth/s := by field_simp; exact hg
    constructor
    · apply h.toSmoothOn.mono
      rw [le_div_iff₀ unit_pos]
      exact (mul_le_mul_of_nonneg_left (show unitScale ≤ s by
        unfold unitScale; split; exact hs; exact r₀_ge.trans hs)
          (div_nonneg cut_pos.le (sq_nonneg _))).trans hh
    · exact fun _ x hx a => (h.grad _ hx _).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg a))
    · exact fun _ x y hx hy => (h.diff _ _ hx hy).trans (mul_le_mul_of_nonneg_right hh dist_nonneg)
end Melting.Lower

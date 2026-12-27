import Orientation.Joint.Cutoff

/-! Local Taylor replacement on lattice jets, and the starting linear test. -/
noncomputable section
open Real
namespace Orientation.Joint

def affineJet (o : T) (a : ℝ) (l : Slope) : Jet := fun x => (a + l (x-o),l)
def tangentJet (u : Jet) (o : T) := affineJet o (u o).1 (u o).2
def flat (v : Jet) := ∀ o, tangentJet v o = v

lemma flat_affine (o : T) (a : ℝ) (l : Slope) : flat (affineJet o a l) := by
  intro z
  funext x
  simp [tangentJet,affineJet]
  ring
lemma flat_zero : flat 0 := by intro z; funext x; simp [affineJet,tangentJet]

def replaceAt (u : Jet) (o : T) (s : ℝ) :=
  u + times (cutoff o s) (tangentJet u o - u)
def initialJet (o : T) (s : ℝ) (l : Slope) := times (cutoff o s) (affineJet o 0 l)
def growth := 1 + 512 * cutConstant
lemma growth_pos : 0 < growth := by unfold growth; linarith [cut_pos]

variable {o x : T} {s H : ℝ} {u v : Jet}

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

lemma deviation (hs : 0 < s) (hH : 0 ≤ H) (h : SmoothOn o (8*s) u H) :
    Band o s (tangentJet u o - u) (64*H) := by
  apply Band.of_estimates hs.le hH
  · constructor
    · intro x y hx hy
      rw [show err (tangentJet u o - u) x y = -err u x y by
        simp [err,tangentJet,affineJet]; ring,abs_neg]
      exact h.rem _ _ hx hy
    · intro x y hx hy a
      simp only [Pi.sub_apply,tangentJet,affineJet,Prod.snd_sub,AddMonoidHom.sub_apply]
      rw [sub_sub_sub_cancel_left,abs_sub_comm]
      exact h.lip _ _ hx hy a
  · intro x hx
    rw [show ((tangentJet u o - u) x).1 = -err u o x by
      simp [err,tangentJet,affineJet]; ring,abs_neg]
    apply (h.rem _ _ (by simp; positivity) hx).trans
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hx 2) hH]
  · intro x hx a
    simp only [Pi.sub_apply,tangentJet,affineJet,Prod.snd_sub,AddMonoidHom.sub_apply]
    rw [abs_sub_comm]
    apply (h.lip _ _ (by simp; positivity) hx a).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left hx hH]

theorem replace_smooth (hs : 0 < s) (hH : 0 ≤ H) (h : SmoothOn o (8*s) u H) :
    SmoothOn o (8*s) (replaceAt u o s) (growth*H) := by
  have hp := cut_pos
  have hv := (cutoff_band o hs).times (deviation hs hH h) hs.le (by positivity) (by positivity)
  apply (h.add hv.toSmoothOn).mono
  unfold growth
  field_simp
  nlinarith [mul_nonneg hp.le hH]

lemma linear_band (o : T) (hs : 0 < s) (l : Slope) (hl : ∀ a, |l a| ≤ 2*‖a‖) :
    Band o s (affineJet o 0 l) (64*(2/s)) := by
  apply Band.of_estimates hs.le (by positivity)
  · constructor
    · intro x y hx hy
      have hh : err (affineJet o 0 l) x y = 0 := by simp [err,affineJet]
      rw [hh,abs_zero]; positivity
    · intro x y _ _ a
      simp only [affineJet,sub_self,abs_zero]; positivity
  · intro x hx
    simp only [affineJet,zero_add]
    apply (hl _).trans
    rw [← dist_eq_norm,show 64*(2/s)*s^2 = 128*s by field_simp; ring]
    linarith
  · intro x _ a
    apply (hl a).trans
    rw [show 8*(2/s)*s = 16 by field_simp; ring]
    linarith [norm_nonneg a]

theorem initial_smooth (o : T) (hs : 0 < s) (l : Slope) (hl : ∀ a, |l a| ≤ 2*‖a‖) :
    SmoothOn o (8*s) (initialJet o s l) (growth/s) := by
  have hp := cut_pos
  have hh := (cutoff_band o hs).times (linear_band o hs l hl) hs.le (by positivity) (by positivity)
  apply hh.toSmoothOn.mono
  unfold growth
  field_simp
  linarith

end Orientation.Joint

import Orientation.Joint.Ramp

/-! Compact square cutoff in lattice coordinates. -/
noncomputable section
open Real
namespace Orientation.Joint

def coordX : Slope := ⟨⟨fun x => x.1,by simp⟩,by intros; simp⟩
def coordY : Slope := ⟨⟨fun x => x.2,by simp⟩,by intros; simp⟩

lemma norm_xy (x : T) : ‖x‖ = max |coordX x| |coordY x| := by
  simp [coordX,coordY,Prod.norm_def,Int.norm_eq_abs]
lemma x_bound (x : T) : |coordX x| ≤ ‖x‖ := by rw [norm_xy]; exact le_max_left _ _
lemma y_bound (x : T) : |coordY x| ≤ ‖x‖ := by rw [norm_xy]; exact le_max_right _ _

def strip (o : T) (s : ℝ) (l : Slope) :=
  times (rampJet o s l) (rampJet o s (-l))

def cutoff (o : T) (s : ℝ) := times (strip o s coordX) (strip o s coordY)
def stripConstant : ℝ := 4 * 256^2
def cutConstant : ℝ := 4 * stripConstant^2
def unitJet : ℝ × Slope := (1,0)

lemma times_one {u v : Jet} {x : T} (h : u x = unitJet) : times u v x = v x := by
  simp [times,h,unitJet]

lemma times_zero {u v : Jet} {x : T} (h : u x = 0 ∨ v x = 0) : times u v x = 0 := by
  rcases h with h|h <;> simp [times,h]

variable {o x : T} {s : ℝ}

lemma ramp_one {l : Slope} (hs : 0 < s) (h : -2*s ≤ l (x-o)) :
    rampJet o s l x = unitJet := by
  obtain ⟨ha,hb⟩ := ramp_high hs (show 2*s ≤ 4*s+l (x-o) by linarith)
  simp [rampJet,ha,hb,unitJet,-map_sub]

lemma ramp_zero {l : Slope} (hs : 0 < s) (h : l (x-o) ≤ -4*s) :
    rampJet o s l x = 0 := by
  obtain ⟨ha,hb⟩ := ramp_low hs (show 4*s+l (x-o) ≤ 0 by linarith)
  simp [rampJet,ha,hb,-map_sub]

lemma strip_one {l : Slope} (hs : 0 < s) (h : |l (x-o)| ≤ 2*s) :
    strip o s l x = unitJet := by
  rw [strip,times_one (ramp_one hs (by linarith [abs_le.mp h] : -2*s ≤ l (x-o)))]
  apply ramp_one hs
  rw [AddMonoidHom.neg_apply]
  linarith [abs_le.mp h]

lemma strip_zero {l : Slope} (hs : 0 < s) (h : 4*s ≤ |l (x-o)|) :
    strip o s l x = 0 := by
  apply times_zero
  rw [le_abs] at h
  rcases h with h|h
  · exact Or.inr (ramp_zero hs (by rw [AddMonoidHom.neg_apply]; linarith))
  · exact Or.inl (ramp_zero hs (by linarith))

lemma cutoff_one (hs : 0 < s) (h : dist x o ≤ 2*s) : cutoff o s x = unitJet := by
  rw [dist_eq_norm,norm_xy,max_le_iff] at h
  rw [cutoff,times_one (strip_one hs h.1),strip_one hs h.2]

lemma cutoff_zero (hs : 0 < s) (h : 4*s ≤ dist x o) : cutoff o s x = 0 := by
  rw [dist_eq_norm,norm_xy,le_max_iff] at h
  exact times_zero (h.imp (strip_zero hs) (strip_zero hs))

lemma strip_band (o : T) (hs : 0 < s) (l : Slope) (hl : ∀ x, |l x| ≤ ‖x‖) :
    Band o s (strip o s l) (stripConstant / s^2) := by
  have h := ramp_band o hs l hl
  have h' := ramp_band o hs (-l) (fun x => by simpa using hl x)
  convert h.times h' hs.le (by positivity) (by positivity) using 1
  · rfl
  unfold stripConstant
  field_simp
  ring

lemma cut_pos : 0 < cutConstant := by unfold cutConstant stripConstant; positivity

theorem cutoff_band (o : T) (hs : 0 < s) : Band o s (cutoff o s) (cutConstant / s^2) := by
  have ha : 0 ≤ stripConstant / s^2 := by unfold stripConstant; positivity
  convert (strip_band o hs coordX x_bound).times (strip_band o hs coordY y_bound)
    hs.le ha ha using 1
  · rfl
  unfold cutConstant
  field_simp

end Orientation.Joint

import Melting.Fine.Scalar.Corrector

/-! The rank-one part can be removed before the linear equation is
solved. Its scalar multiplier comes from the response to a constant,
unprojected pair of face vectors. -/
noncomputable section
open Orientation Real Finset Filter
open scoped Classical RealInnerProductSpace Topology
namespace Melting.Fine.Scalar
variable {F G : Family} {n m : ℕ}

lemma Bounded.add (hf : Bounded F) (hg : Bounded G) : Bounded (F+G) := by
  obtain ⟨A,ha,h₁⟩ := hf
  obtain ⟨B,hb,h₂⟩ := hg
  refine ⟨A+B,add_nonneg ha hb,?_⟩
  filter_upwards [h₁,h₂] with s hs ht
  exact (rms_add _ _).trans (add_le_add hs ht)
lemma Bounded.smul (hf : Bounded F) (c : ℝ) : Bounded (c • F) := by
  obtain ⟨A,ha,h₁⟩ := hf
  refine ⟨|c| * A,by positivity,?_⟩
  filter_upwards [h₁] with s hs
  rw [Pi.smul_apply,rms_smul]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)

lemma act_times (D : Ops) (a : Point → ℝ) (F : Family) :
    act D (times a F) = times a (act D F) := act_smul _ _ _

namespace Gas.Warm
variable {w β r L : ℝ} (h : Warm w β r L)

lemma static_const {f : ∀ s : Point, Output s.2.1} : Static (fun s _ => f s) :=
  fun _ _ => (avg_const _).symm
lemma static_plane (q) : Static (plane q ray) := fun _ _ => (avg_const _).symm
lemma static_face : Static (repeatFace ray) := static_const

lemma Static.times (a : Point → ℝ) (h : Static F) : Static (Scalar.times a F) := by
  intro s ω
  change a s • F s ω = avg (fun ω => a s • F s ω)
  rw [avg_smul,h s ω]

lemma response_times (a : Point → ℝ) (F : Family) :
    h.response (times a F) = times a (h.response F) := by
  funext s
  change h.tangent _ _ (avg (fun ω => a s • F s ω)) = a s • h.tangent _ _ (avg (F s))
  rw [avg_smul,map_smul]

lemma response_rms (F : Family) (s : Point) : rms (h.response F s) ≤ rms (F s) := by
  apply rms_bound (rms_nn _)
  intro ω
  have ht := (h.tangent_bound _ _ (avg (F s)) ω).trans (rms_mean _)
  unfold response
  linarith only [ht,norm_nonneg (h.tangent _ _ (avg (F s)) ω)]

lemma response_near (he : Near F G) : Near (h.response F) (h.response G) := by
  have hh : h.response (F-G) = h.response F-h.response G := by
    funext s
    change h.tangent _ _ (avg (fun ω => F s ω-G s ω)) = _
    rw [avg_sub,map_sub]; rfl
  intro ε hε
  filter_upwards [he ε hε] with s hs
  have ht := h.response_rms (F-G) s
  rw [hh,Pi.sub_apply] at ht
  exact ht.trans hs

def correct : Family := h.response (repeatFace ray)
def gain (s : Point) := uptake (h.correct s) (ray s)
def inverseGain (s : Point) := 1-h.gain s

lemma gain_bound (s : Point) (hs : Orientation.sq (ray s) = 1) :
    |h.gain s| ≤ 1/3 := by
  have he : avg (repeatFace ray s) = faceVec _ (ray s) := avg_const _
  have hd : ‖avg (h.correct s)‖ ≤ √(denom s.2.1)/3 := by
    apply norm_avg_le
    intro ω
    rw [le_div_iff₀ (by norm_num),mul_comm]
    apply (h.tangent_bound _ _ _ _).trans
    rw [he,face_unit _ hs]
  rw [gain,uptake,abs_div,abs_of_pos (denom_pos _),div_le_iff₀ (denom_pos _)]
  apply (abs_real_inner_le_norm _ _).trans
  rw [face_unit _ hs]
  apply (mul_le_mul_of_nonneg_right hd (sqrt_nonneg _)).trans_eq
  rw [div_mul_eq_mul_div,mul_self_sqrt (denom_pos _).le]; ring

lemma inverse_bound : ∀ᶠ s in bulk, |h.inverseGain s| ≤ 2 := by
  filter_upwards [ray_unit] with s hs
  have hh := abs_le.mp (h.gain_bound s hs)
  unfold inverseGain; rw [abs_le]; constructor <;> linarith

lemma correct_regular : RegularField h.correct :=
  h.response_regular static_face (face_simple ray_unit).regular

lemma remove_rank (q) :
    times h.inverseGain (plane q ray) + act (wave (pulse q)) (h.flow h.correct + rank h.correct) =
      act (wave (pulse q)) (repeatFace ray + h.flow h.correct) := by
  have hr : rank h.correct = times h.gain (repeatFace ray) := rfl
  rw [hr,act_add,act_times,act_add]
  unfold plane times inverseGain
  funext s
  simp only [Pi.add_apply,sub_smul,one_smul]; abel

theorem modulate {p q} (ht : Tone p q) :
    Near (times h.inverseGain (h.response (plane q ray)))
      (act (wave (pulse q)) h.correct) := by
  let A := wave (pulse q)
  let V := times h.inverseGain (plane q ray)
  have hz : h.Steady V (times h.inverseGain (h.response (plane q ray))) := by
    rw [← h.response_times]
    exact h.response_eq (Static.times _ (static_plane _))
  apply h.steady_near V hz
  have he := (Near.refl V).add (h.flow_comm h.correct_regular ht)
  unfold V at he
  rw [h.remove_rank] at he
  have hu := (h.linear_near h.state he).trans
    (h.linear_comm h.state ((face_simple ray_unit).regular.add (h.flow_regular h.correct_regular))
      ht.slow)
  have hi : h.linear h.state (repeatFace ray+h.flow h.correct) = h.correct :=
    h.response_eq static_face
  rw [hi] at hu
  exact hu

end Gas.Warm

def mix (F G : Family) (s : Point) :=
  ⟪avg (F s),avg (G s)⟫ / denom s.2.1

lemma mix_le (F G : Family) (s : Point) : |mix F G s| ≤ rms (F s)*rms (G s) := by
  rw [mix,abs_div,abs_of_pos (denom_pos _),div_le_iff₀ (denom_pos _)]
  apply (abs_real_inner_le_norm _ _).trans
  apply (mul_le_mul (rms_mean _) (rms_mean _) (norm_nonneg _)
    (mul_nonneg (rms_nn _) (width_pos _).le)).trans
  rw [mul_mul_mul_comm,← pow_two]
  exact mul_le_mul_of_nonneg_left ((le_sqrt (width_pos _).le (denom_pos _).le).mp (width_le _))
    (mul_nonneg (rms_nn _) (rms_nn _))

lemma mix_sub (F G H : Family) (s : Point) : mix (F-G) H s = mix F H s - mix G H s := by
  simp only [mix,Pi.sub_apply,show F s-G s = fun ω => F s ω-G s ω from rfl,
    avg_sub,inner_sub_left,sub_div]
lemma mix_comm (F G : Family) (s : Point) : mix F G s = mix G F s := by
  rw [mix,mix,real_inner_comm]
lemma mix_times (a : Point → ℝ) (F G : Family) (s : Point) :
    mix (times a F) G s = a s * mix F G s := by
  change ⟪avg (fun ω => a s • F s ω),avg (G s)⟫ / _ = _
  rw [avg_smul,real_inner_smul_left,mul_div_assoc]; rfl

lemma mix_change {F' G' : Family} (hf : Near F F') (hg : Near G G') (hb : Bounded F')
    (hc : Bounded G') :
    Tendsto (fun s => mix F G s - mix F' G' s) bulk (𝓝 0) := by
  obtain ⟨B,hB,h₁⟩ := hb
  obtain ⟨C,hC,h₂⟩ := hg.bounded hc
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ,hδ,_,hh⟩ := choose_small (B+C) (half_pos he)
  filter_upwards [hf _ hδ,hg _ hδ,h₁,h₂] with s hs ht hu hv
  have h₃ := (mix_le (F-F') G s).trans (mul_le_mul hs hv (rms_nn _) hδ.le)
  have h₄ := (mix_le (G-G') F' s).trans (mul_le_mul ht hu (rms_nn _) hδ.le)
  rw [mix_sub,abs_le] at h₃
  rw [mix_sub,mix_comm G,mix_comm G',abs_le] at h₄
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith only [h₃,h₄,hh,he]

end Melting.Fine.Scalar

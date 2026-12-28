import Melting.Fine.Upper.Disks

/-! The coefficient of the current correction is exponentially small
for fixed cost. The inner exponent is chosen only after fixing β. -/
noncomputable section
open Orientation Real Filter
open Melting.Fine.Lower (area_pos area_sq)
open scoped Topology
namespace Melting.Fine.Upper

def penalty := 2 * (12*131072) * (256*π^2)
lemma penalty_pos : 0 < penalty := by unfold penalty; positivity

structure HotEnough (w β ε : ℝ) : Prop where
  pos : 0 < ε
  scale : 9 ≤ π/rate w β
  small : activity (π/rate w β) ≤ 1/131072
  pay : penalty*activity (π/rate w β) ≤ (β*w/4)*(ε/2)

lemma rate_pos {w β : ℝ} (hw : 0 < w) (hb : 0 < β) : 0 < rate w β := by
  unfold rate; positivity

theorem hot {w : ℝ} (hw : 0 < w) :
    ∃ b C c : ℝ, 0 < b ∧ 0 < C ∧ 0 < c ∧ ∀ β : ℝ, 0 < β → β ≤ b →
      HotEnough w β (error C c β) := by
  let c := π^2 / (2*(1+24*w))
  let K := 9 + |log (131072*Hot.totalTaxi)|
  let C := 8 * penalty * exp 9 * Hot.totalTaxi / (c*w)
  have hc : 0 < c := by unfold c; positivity
  have hk : 0 < K := by unfold K; positivity
  have ht := Hot.taxi_pos
  have hp := penalty_pos
  have hC : 0 < C := by unfold C; positivity
  refine ⟨2*c/K,C,c,by positivity,hC,hc,?_⟩
  intro β hb hu
  have he : π/rate w β = 2*c/β := by unfold rate c; field_simp
  have hh : K ≤ π/rate w β := by
    rw [he,le_div_iff₀ hb,mul_comm]; exact (le_div_iff₀ hk).mp hu
  refine ⟨by unfold error; positivity,?_,?_,?_⟩
  · unfold K at hh; linarith [abs_nonneg (log (131072*Hot.totalTaxi))]
  · rw [activity,le_div_iff₀ (by norm_num : (0:ℝ)<131072),mul_assoc,mul_comm Hot.totalTaxi,
      ← exp_log (show 0 < 131072*Hot.totalTaxi by positivity),← exp_add,exp_le_one_iff]
    unfold K at hh
    linarith [le_abs_self (log (131072*Hot.totalTaxi))]
  · have h₁ : exp (-c/β) ≤ β/c := by
      rw [neg_div,exp_neg,← inv_div c β,inv_le_inv₀ (exp_pos _) (div_pos hc hb)]
      linarith [add_one_le_exp (c/β)]
    rw [activity,he,show 9-2*c/β = 9+(-c/β)+(-c/β) by ring,exp_add,exp_add]
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ exp 9 * exp (-c/β))) ht.le) hp.le)
    unfold error C
    exact le_of_eq (by field_simp; ring)

theorem margin {ε : ℝ} (he : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/4 ∧ (1+ε/2)*loss θ + 4*θ ≤ 1+ε := by
  let f := fun t => (1+ε/2)*loss t + 4*t
  have hc : ContinuousAt f 0 := by
    unfold f loss
    fun_prop (disch := norm_num)
  have hf : f 0 < 1+ε := by simp [f,loss]; linarith
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), f t < 1+ε :=
    (hc.eventually (gt_mem_nhds hf)).filter_mono nhdsWithin_le_nhds
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1/4 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  obtain ⟨t,h₁,h₂,h₃⟩ := (ht.and (hu.and self_mem_nhdsWithin)).exists
  exact ⟨t,h₃,h₂,h₁.le⟩

lemma amplitude_pos {w β : ℝ} (hw : 0 < w) (hb : 0 < β) :
    0 < amplitude w β := by
  have := area_pos; unfold amplitude; positivity

lemma eta_eq (w β : ℝ) : eta₀ w β = 6*amplitude w β := by
  unfold eta₀ amplitude; ring

lemma leading {w β : ℝ} (hw : 0 < w) (hb : 0 < β) :
    β*w/4 * (2*amplitude w β^2*(3*π/area)) = eta₀ w β := by
  have ha := area_pos
  unfold amplitude eta₀
  field_simp
  nlinarith only [area_sq]

end Melting.Fine.Upper

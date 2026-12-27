import Melting.Upper.Uniform
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Real uniqueness and agreement of the local analytic continuations. -/
noncomputable section
open Orientation Real Filter Metric
open scoped Topology
namespace Melting.Upper

variable {κ K : ℝ} {g h : V}

lemma law_pos (hk : 1 ≤ κ) (g : V) (i : T) : 0 < law κ g i :=
  div_pos (exp_pos _) (normalizer_pos hk g)

lemma log_law (hk : 1 ≤ κ) (g : V) (i : T) :
    log (law κ g i) = dot g (vec i) - κ * Orientation.sq (lat i) - log (normalizer κ g) := by
  rw [law,weight,log_div (exp_pos _).ne' (normalizer_pos hk _).ne',log_exp,logWeight]

private lemma log_diff (hk : 1 ≤ κ) (g h x : V) :
    HasSum (fun i => law κ x i * (log (law κ g i)-log (law κ h i)))
      (dot (g-h) (mean κ x) - (log (normalizer κ g)-log (normalizer κ h))) := by
  let H := law_envelope hk le_rfl x
  let a := dot (g-h) (mean κ x) - (log (normalizer κ g)-log (normalizer κ h))
  have hs := (H.centered.mean (g-h)).add (H.total.mul_right a)
  rw [zero_add,one_mul] at hs
  refine hs.congr_fun fun i => ?_
  rw [log_law hk,log_law hk]
  simp [a,mean,dot,disp]
  ring

theorem mean_injective (hk : 1 ≤ κ) : Function.Injective (mean κ) := by
  intro g h he
  have hs := (log_diff hk g h g).sub (log_diff hk g h h)
  rw [he,sub_self] at hs
  simp only [← sub_mul] at hs
  have hp (i : T) (hi : law κ g i ≠ law κ h i) :
      0 < (law κ g i-law κ h i)*(log (law κ g i)-log (law κ h i)) := by
    rcases lt_or_gt_of_ne hi with hl|hl
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hl) (sub_neg.mpr
        (log_lt_log (law_pos hk _ _) hl))
    · exact mul_pos (sub_pos.mpr hl) (sub_pos.mpr (log_lt_log (law_pos hk _ _) hl))
  have hz (i : T) : dot g (vec i) - dot h (vec i) =
      log (normalizer κ g) - log (normalizer κ h) := by
    have h0 : law κ g i = law κ h i := by
      by_contra hn
      have hb := hs.summable.le_tsum i fun j _ => by
        by_cases hc : law κ g j = law κ h j
        · simp [hc]
        · exact (hp j hc).le
      rw [hs.tsum_eq] at hb
      exact (hp i hn).not_ge hb
    have h' := congrArg log h0
    rw [log_law hk,log_law hk] at h'
    linarith
  have h₀ := hz 0
  have h₁ := hz a
  have h₂ := hz b
  simp [vec,dot,a,b] at h₀ h₁ h₂
  exact Prod.ext (by linarith) (by linarith)

def imaginary (q : CV) : V := (q.1.im,q.2.im)
def line (q : CV) (t : ℂ) := proj q + t • liftR (imaginary q)

lemma line_real (q : CV) (t : ℝ) :
    line q t = liftR (realPart q + t • imaginary q) := by
  simp [line,proj,liftR,realPart,imaginary,Prod.smul_mk]

lemma line_I (q : CV) : line q Complex.I = q := by
  apply Prod.ext <;> simp [line,proj,liftR,realPart,imaginary] <;> rw [mul_comm,Complex.re_add_im]

lemma imaginary_le (q : CV) (x : V) : ‖imaginary q‖ ≤ ‖q-liftR x‖ := by
  rw [Prod.norm_def,Prod.norm_def]
  simpa [imaginary,liftR] using max_le_max (Complex.abs_im_le_norm (q.1-x.1))
    (Complex.abs_im_le_norm (q.2-x.2))

private lemma line_bound {q : CV} {x : V} (hq : ‖q-liftR x‖ ≤ chartRadius K / 3)
    {t : ℂ} (ht : t ∈ ball (0:ℂ) 2) : ‖line q t - liftR x‖ ≤ chartRadius K := by
  rw [line,add_sub_right_comm]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_liftR]
  rw [mem_ball,dist_zero_right] at ht
  linarith only [(proj_dist q x).trans hq,
    mul_le_mul ht.le ((imaginary_le q x).trans hq) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]

def Chart.value (c : Chart κ K g) (q : CV) : CV × ℂ × ℂ :=
  let d := q-liftR (mean κ g)
  (c.h d,c.l d,c.a d)

lemma Chart.value_holo (c : Chart κ K g) {s : Set ℂ} (hs : IsOpen s) {f : ℂ → CV}
    (hf : DifferentiableOn ℂ f s) (hf' : ∀ t ∈ s, ‖f t-liftR (mean κ g)‖ ≤ chartRadius K) :
    DifferentiableOn ℂ (fun t => c.value (f t)) s := by
  obtain ⟨h₁,h₂,h₃⟩ := c.holo s hs _ (hf.sub (differentiableOn_const _)) hf'
  exact h₁.prodMk (h₂.prodMk h₃)

lemma Chart.value_real (c : Chart κ K g) {x : V} (hx : ‖liftR x-liftR (mean κ g)‖ ≤ chartRadius K) :
    ∃ v, mean κ v = x ∧ c.value (liftR x) = (liftR v,(ell κ v:ℂ),(amp κ v:ℂ)) := by
  rw [← liftR_sub,norm_liftR] at hx
  obtain ⟨v,hv,hm,hl,ha⟩ := c.real _ hx
  refine ⟨v,by simpa using hm,?_⟩
  rw [Chart.value,← liftR_sub]
  exact Prod.ext hv (Prod.ext hl ha)

theorem agreement (hk : 1 ≤ κ) (c : Chart κ K g) (c' : Chart κ K h) {q : CV}
    (hq : ‖q-liftR (mean κ g)‖ ≤ chartRadius K / 3)
    (hq' : ‖q-liftR (mean κ h)‖ ≤ chartRadius K / 3) : c.value q = c'.value q := by
  let s := ball (0:ℂ) 2
  have hs : IsOpen s := isOpen_ball
  have hl : DifferentiableOn ℂ (line q) s := by unfold line; fun_prop
  have hd := c.value_holo hs hl fun _ ht => line_bound hq ht
  have hd' := c'.value_holo hs hl fun _ ht => line_bound hq' ht
  have h0 : (0:ℂ) ∈ s := mem_ball_self (by norm_num)
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Complex.ofReal_ne_zero.mpr hx
  have he : ∃ᶠ t in 𝓝[≠] (0:ℂ), c.value (line q t) = c'.value (line q t) := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [ht.eventually (show ∀ᶠ t in 𝓝[≠] (0:ℂ), t ∈ s from
      mem_nhdsWithin_of_mem_nhds (hs.mem_nhds h0))] with t ht'
    have h₁ := line_bound hq ht'
    have h₂ := line_bound hq' ht'
    rw [line_real] at h₁ h₂ ⊢
    obtain ⟨v,hv,he⟩ := c.value_real h₁
    obtain ⟨w,hw,he'⟩ := c'.value_real h₂
    rw [he,he',mean_injective hk (hv.trans hw.symm)]
  have hi : Complex.I ∈ s := by simp [s,mem_ball]
  simpa only [line_I] using (hd.analyticOnNhd hs).eqOn_of_preconnected_of_frequently_eq
    (hd'.analyticOnNhd hs) (convex_ball _ _).isPreconnected h0 he hi

end Melting.Upper

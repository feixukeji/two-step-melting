import Melting.Fine.Polarization

/-! The tensor limit reduces to a scalar limit with a uniform O(|k|)
error. The scalar is specified by finite volume second moments. -/
noncomputable section
open Orientation Real Filter
open scoped Topology
namespace Melting.Fine

variable {w β C ε χ : ℝ}

lemma length_limit : Tendsto length (𝓝[≠] (0 : V)) (𝓝 0) := by
  have h : Continuous length := by unfold length Orientation.sq dot; fun_prop
  simpa [length] using ((h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : V)}ᶜ)))

theorem rank_one (hw : 0 < w) (hb : 0 < β) (i j : Axis) :
    Tendsto (fun k => bulkSpectrum w β k i j - longitudinal w β (coefficient w β k) k i j)
      (𝓝[≠] (0 : V)) (𝓝 0) := by
  have hh := (length_limit.const_mul (4*frameConst w β)).add
    ((length_limit.pow 2).const_mul (frameConst w β))
  simp only [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at hh
  apply squeeze_zero_norm' _ hh
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact polarization_bound hw hb hk i j

theorem directional_limit (hw : 0 < w) (hb : 0 < β)
    (hc : Tendsto (coefficient w β) (𝓝[≠] 0) (𝓝 χ)) (i j : Axis) :
    Tendsto (fun k => bulkSpectrum w β k i j - longitudinal w β χ k i j)
      (𝓝[≠] (0 : V)) (𝓝 0) := by
  have he : Tendsto (fun k => longitudinal w β (coefficient w β k) k i j -
      longitudinal w β χ k i j) (𝓝[≠] (0 : V)) (𝓝 0) := by
    have hh := ((hc.sub_const χ).div_const (β*w)).abs
    rw [sub_self,zero_div,abs_zero] at hh
    apply squeeze_zero_norm' _ hh
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hu := direction_unit (k := k) hk
    rw [longitudinal_eq,longitudinal_eq,← sub_mul,← sub_mul,← Complex.ofReal_sub,
      ← sub_div,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (by positivity) (coord_small hu j)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (coord_small hu i))
  simpa only [sub_add_sub_cancel,add_zero] using (rank_one hw hb i j).add he

/-- The nested suprema can be evaluated from the finite-box energies
alone by `intensity` and `rates`. -/
def nearValues (w β : ℝ) (n : ℕ) : Set ℝ :=
  {x | ∃ k : V, k ≠ 0 ∧ ‖k‖ ≤ 1/((n:ℝ)+1) ∧ x = coefficient w β k}

def upperValue (w β : ℝ) (n : ℕ) := sSup (nearValues w β n)
def lowerValue (w β : ℝ) (n : ℕ) := sInf (nearValues w β n)
def susceptibility (w β : ℝ) := ⨅ n, upperValue w β n

lemma near_nonempty (w β : ℝ) (n : ℕ) : (nearValues w β n).Nonempty := by
  let a := 1/((n:ℝ)+1)
  have ha : 0 < a := by unfold a; positivity
  exact ⟨_,(a,0),fun h => ha.ne' (congrArg Prod.fst h),
    by change ‖(a,(0:ℝ))‖ ≤ a; simp [Prod.norm_def,abs_of_pos ha,ha.le],rfl⟩

lemma near_anti (w β : ℝ) : Antitone (nearValues w β) := by
  intro n m h
  rintro _ ⟨k,hk,hk',rfl⟩
  exact ⟨k,hk,hk'.trans (one_div_le_one_div_of_le (by positivity)
    (by gcongr)),rfl⟩

lemma near_below (hw : 0 < w) (hb : 0 < β) (n : ℕ) : 0 ∈ lowerBounds (nearValues w β n) := by
  rintro _ ⟨k,hk,_,rfl⟩; exact (coefficient_bounds hw hb hk).1

lemma near_above (hw : 0 < w) (hb : 0 < β) (n : ℕ) : 1 ∈ upperBounds (nearValues w β n) := by
  rintro _ ⟨k,hk,_,rfl⟩; exact (coefficient_bounds hw hb hk).2

lemma envelopes (hw : 0 < w) (hb : 0 < β) (n : ℕ) :
    0 ≤ lowerValue w β n ∧ lowerValue w β n ≤ upperValue w β n ∧ upperValue w β n ≤ 1 := by
  obtain ⟨x,hx⟩ := near_nonempty w β n
  exact ⟨le_csInf ⟨x,hx⟩ (near_below hw hb n),
    (csInf_le ⟨_,near_below hw hb n⟩ hx).trans (le_csSup ⟨_,near_above hw hb n⟩ hx),
    csSup_le ⟨x,hx⟩ (near_above hw hb n)⟩

lemma upper_antitone (hw : 0 < w) (hb : 0 < β) : Antitone (upperValue w β) :=
  fun _ _ h => csSup_le_csSup ⟨_,near_above hw hb _⟩ (near_nonempty _ _ _) (near_anti _ _ h)

theorem susceptibility_limit (hw : 0 < w) (hb : 0 < β) :
    Tendsto (upperValue w β) atTop (𝓝 (susceptibility w β)) := by
  refine tendsto_atTop_ciInf (upper_antitone hw hb) ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact (envelopes hw hb n).1.trans (envelopes hw hb n).2.1

theorem susceptibility_bounds (hw : 0 < w) (hb : 0 < β) :
    0 ≤ susceptibility w β ∧ susceptibility w β ≤ 1 :=
  ⟨ge_of_tendsto (susceptibility_limit hw hb) (.of_forall fun n =>
    (envelopes hw hb n).1.trans (envelopes hw hb n).2.1),
    le_of_tendsto (susceptibility_limit hw hb) (.of_forall fun n => (envelopes hw hb n).2.2)⟩

theorem susceptibility_series (hw : 0 < w) (hb : 0 < β) :
    HasSum (fun n => upperValue w β n - upperValue w β (n+1))
      (upperValue w β 0 - susceptibility w β) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (fun n => sub_nonneg.mpr (upper_antitone hw hb (Nat.le_succ n))) _).mpr
  simp_rw [Finset.sum_range_sub']
  exact tendsto_const_nhds.sub (susceptibility_limit hw hb)

lemma eventually_near (w β : ℝ) (n : ℕ) :
    ∀ᶠ k in 𝓝[≠] (0 : V), coefficient w β k ∈ nearValues w β n := by
  have hr : 0 < 1/((n:ℝ)+1) := by positivity
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0 : V) hr)] with k hk h
  exact ⟨k,hk,by simpa using (Metric.mem_ball.mp h).le,rfl⟩

def VanishingOscillation (w β : ℝ) :=
  Tendsto (fun n => upperValue w β n - lowerValue w β n) atTop (𝓝 0)

theorem scalar_limit (hw : 0 < w) (hb : 0 < β) (ho : VanishingOscillation w β) :
    Tendsto (coefficient w β) (𝓝[≠] 0) (𝓝 (susceptibility w β)) := by
  have hd := susceptibility_limit hw hb
  have hl : Tendsto (lowerValue w β) atTop (𝓝 (susceptibility w β)) := by
    simpa only [sub_sub_cancel,sub_zero] using hd.sub ho
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨n,hn⟩ := (hl.eventually_const_lt ha).exists
    filter_upwards [eventually_near w β n] with k hk
    exact hn.trans_le (csInf_le ⟨_,near_below hw hb n⟩ hk)
  · intro a ha
    obtain ⟨n,hn⟩ := (hd.eventually_lt_const ha).exists
    filter_upwards [eventually_near w β n] with k hk
    exact lt_of_le_of_lt (le_csSup ⟨_,near_above hw hb n⟩ hk) hn

theorem spectrum_of_scalar (hw : 0 < w) (hb : 0 < β) (hC : transConst w ≤ C)
    (ho : VanishingOscillation w β) (hl : 1 - ε ≤ susceptibility w β) :
    Spectrum w β C ε := by
  refine ⟨susceptibility w β,hl,(susceptibility_bounds hw hb).2,bulkSpectrum w β,
    .of_forall fun k => ⟨spectrum_limit hw hb k,?_⟩,directional_limit hw hb (scalar_limit hw hb ho)⟩
  intro e he ho'
  exact (transverse hw hb k e he ho').trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg' _)) hb.le)

end Melting.Fine

import Melting.Fine.Direction

/-! The convergent formula in terms of finite-box moments. Neither the
summands nor their index sets refer to the infinite-volume spectrum. -/
noncomputable section
open Orientation Filter
open scoped Topology
namespace Melting.Fine

def finiteValues (w β : ℝ) (m : ℕ) : Set ℝ :=
  {v | ∃ k : V, k ≠ 0 ∧ ‖k‖ ≤ 1/((m:ℝ)+1) ∧ ∃ z : T, ∃ n : ℕ,
    v = power w β k (realPol (direction k)) (box z n) / (n+2:ℝ)^2}

def a (w β : ℝ) (m : ℕ) := β*w*sSup (finiteValues w β m)

variable {w β : ℝ}

lemma a_eq (hw : 0 < w) (hb : 0 < β) (m : ℕ) : a w β m = upperValue w β m := by
  obtain ⟨_,k,hk,hn,_⟩ := near_nonempty w β m
  have hn' : (finiteValues w β m).Nonempty := ⟨_,k,hk,hn,0,0,rfl⟩
  have hp := mul_pos hb hw
  have h (x) (hx : x ∈ finiteValues w β m) : β*w*x ≤ upperValue w β m := by
    obtain ⟨k,hk,hn,z,n,rfl⟩ := hx
    apply (mul_le_mul_of_nonneg_left (le_intensity hw hb k _ z n) hp.le).trans
    exact le_csSup ⟨_,near_above hw hb _⟩ ⟨k,hk,hn,rfl⟩
  have hu : upperValue w β m / (β*w) ∈ upperBounds (finiteValues w β m) :=
    fun x hx => (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact h x hx)
  apply le_antisymm
  · rw [a,mul_comm,← le_div_iff₀ hp]
    exact csSup_le hn' hu
  · apply csSup_le (near_nonempty w β m)
    rintro _ ⟨k,hk,hn,rfl⟩
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply csSup_le (s := rates w β k (realPol (direction k))) ⟨_,0,0,rfl⟩
    rintro _ ⟨z,n,rfl⟩
    exact le_csSup ⟨_,hu⟩ ⟨k,hk,hn,z,n,rfl⟩

theorem box_formula (hw : 0 < w) (hb : 0 < β) :
    Antitone (a w β) ∧ Tendsto (a w β) atTop (𝓝 (susceptibility w β)) ∧
    HasSum (fun n => a w β n - a w β (n+1)) (a w β 0 - susceptibility w β) := by
  rw [show a w β = upperValue w β from funext (a_eq hw hb)]
  exact ⟨upper_antitone hw hb,susceptibility_limit hw hb,susceptibility_series hw hb⟩

/-- The sum in (11.12), with the same coefficient as the directional
asymptotic. This expression uses the positive-phase charge of the actual
finite samples, including every active boundary face. -/
def chi (w β : ℝ) := a w β 0 - ∑' n, (a w β n - a w β (n+1))

def Formula (w β : ℝ) : Prop :=
  (∀ k, BoxLimit (spectrum w β k) (bulkSpectrum w β k)) ∧
  (∀ i j, Tendsto (fun k => bulkSpectrum w β k i j - longitudinal w β (chi w β) k i j)
    (𝓝[≠] (0:V)) (𝓝 0)) ∧
  (∀ k, Transverse (transConst w) β (bulkSpectrum w β k) k) ∧
  (∀ m, HasSum (fun n => a w β (n+m) - a w β (n+m+1)) (a w β m - chi w β))

theorem chi_eq (hw : 0 < w) (hb : 0 < β) : chi w β = susceptibility w β := by
  rw [chi,(box_formula hw hb).2.2.tsum_eq,sub_sub_cancel]

theorem chi_tail (hw : 0 < w) (hb : 0 < β) (m : ℕ) :
    HasSum (fun n => a w β (n+m) - a w β (n+m+1)) (a w β m - chi w β) := by
  have ha := box_formula hw hb
  have hd := (tendsto_add_atTop_iff_nat m).mpr ha.2.1
  rw [chi_eq hw hb]
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (fun n => sub_nonneg.mpr (ha.1 (Nat.le_succ (n+m)))) _).mpr
  have he (n : ℕ) : a w β (n+m+1) = a w β (n+1+m) := by rw [add_right_comm]
  simp_rw [he,Finset.sum_range_sub' (fun n => a w β (n+m)),zero_add]
  exact tendsto_const_nhds.sub hd

theorem with_formula (hw : 0 < w) (hb : 0 < β) (ho : VanishingOscillation w β) :
    Formula w β := by
  have h := directional_limit hw hb (scalar_limit hw hb ho)
  rw [← chi_eq hw hb] at h
  exact ⟨spectrum_limit hw hb,h,transverse hw hb,chi_tail hw hb⟩

end Melting.Fine

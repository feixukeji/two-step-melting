import Melting.Upper.Convolution
import Orientation.Tails

noncomputable section
open Orientation Real MeasureTheory
namespace Melting.Upper

def massBound (D : ℝ) := ∑' i : T, exp (D - taxicab i)
def momentBound (D : ℝ) := massBound (D + 8*massBound D)
def bary (p : T → ℝ) := ∑' i, p i • vec i

lemma massBound_sum (D : ℝ) :
    HasSum (fun i => exp (D - taxicab i)) (massBound D) := by
  have h := integrable_count_iff.mp latticeTail
  simp only [Real.norm_eq_abs,abs_of_pos (exp_pos _)] at h
  apply Summable.hasSum
  simp_rw [sub_eq_add_neg,exp_add]
  exact h.mul_left _

lemma massBound_pos (D : ℝ) : 0 < massBound D :=
  (exp_pos _).trans_le ((massBound_sum D).summable.le_tsum 0 (fun _ _ => exp_nonneg _))

lemma taxi_pos (i : T) : 0 ≤ taxicab i := by unfold taxicab; positivity
lemma vec_le (i : T) : ‖vec i‖ ≤ taxicab i := by
  simp only [vec,Prod.norm_def,taxicab,Int.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

@[simp] lemma vec_add (i z : T) : vec (i+z) = vec i + vec z := by
  ext <;> simp [vec]

/-- Uniform bounds relative to a lattice point z, without any bound on z itself. -/
structure Envelope (p : T → ℝ) (z : T) (m D : ℝ) : Prop where
  pos : 0 < m
  nonneg : ∀ i, 0 ≤ p i
  total : HasSum p 1
  upper : ∀ i, p (i+z) ≤ exp (D - 10*taxicab i)
  atoms : m ≤ p z ∧ m ≤ p (a+z) ∧ m ≤ p (b+z)

variable {p : T → ℝ} {z : T} {m D : ℝ}

lemma Envelope.bary_sum (H : Envelope p z m D) :
    HasSum (fun i => p i • vec i) (bary p) ∧ ‖bary p - vec z‖ ≤ massBound D := by
  have hb (i : T) : ‖p (i+z) • vec i‖ ≤ exp (D - taxicab i) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (H.nonneg _)]
    have hv : ‖vec i‖ ≤ exp (taxicab i) := by
      linarith only [vec_le i,add_one_le_exp (taxicab i)]
    apply (mul_le_mul (H.upper i) hv (norm_nonneg _) (exp_nonneg _)).trans
    rw [← exp_add,exp_le_exp]
    linarith [taxi_pos i]
  have hsum := (massBound_sum D).summable.of_norm_bounded hb
  have hz : HasSum (fun i => p (i+z) • vec z) (vec z) := by
    simpa using (((Equiv.addRight z).hasSum_iff.mpr H.total).smul_const (vec z))
  have h : HasSum (fun i => p i • vec i) ((∑' i, p (i+z) • vec i) + vec z) := by
    apply (Equiv.addRight z).hasSum_iff.mp
    simpa [Function.comp_def,smul_add] using hsum.hasSum.add hz
  rw [bary,h.tsum_eq,add_sub_cancel_right]
  exact ⟨h,hsum.hasSum.norm_le_of_bounded (massBound_sum D) hb⟩

lemma Envelope.centered (H : Envelope p z m D) :
    Centered p (disp (bary p)) m (momentBound D) := by
  obtain ⟨hμ,hu⟩ := H.bary_sum
  refine ⟨H.pos,(massBound_pos _).le,H.nonneg,H.total,?_,?_,?_⟩
  · intro k
    have h := hμ.sub (H.total.smul_const (bary p))
    have h₁ := h.mapL (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have h₂ := h.mapL (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hs := (h₁.mul_left k.1).add (h₂.mul_left k.2)
    simp only [one_smul,sub_self,map_zero,mul_zero,add_zero] at hs
    refine hs.congr_fun fun i => ?_
    simp [disp,dot]
    ring
  · intro j _ hj
    let f := fun i => p i * (2 * ‖disp (bary p) i‖)^j
    have hb (i : T) : f (i+z) ≤ exp (D + 8*massBound D - taxicab i) := by
      have ht := taxi_pos i
      have hm := massBound_pos D
      have he : 2 * ‖disp (bary p) (i+z)‖ ≤ exp (2*(taxicab i+massBound D)) := by
        rw [disp,vec_add,show vec i + vec z - bary p = vec i - (bary p-vec z) by abel]
        linarith only [norm_sub_le (vec i) (bary p-vec z),vec_le i,hu,
          add_one_le_exp (2*(taxicab i+massBound D))]
      have hs := (pow_le_pow_left₀ (by positivity) he j).trans
        (pow_le_pow_right₀ (one_le_exp_iff.mpr (by positivity)) hj)
      apply (mul_le_mul (H.upper i) hs (by positivity) (exp_nonneg _)).trans
      rw [← exp_nat_mul,← exp_add,exp_le_exp]
      push_cast
      linarith
    have hs := massBound_sum (D+8*massBound D)
    have hf : Summable (f ∘ Equiv.addRight z) :=
      Summable.of_nonneg_of_le (fun i => mul_nonneg (H.nonneg _) (by positivity)) hb hs.summable
    have ht := ((Equiv.addRight z).summable_iff.mp hf).hasSum
    exact ⟨_,hasSum_le hb ((Equiv.addRight z).hasSum_iff.mpr ht) hs,ht⟩
  · intro k
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    rcases le_total |k.1| |k.2| with h|h
    · refine ⟨b+z,z,by simp [b],H.atoms.2.2,H.atoms.1,?_⟩
      rw [max_eq_right h]
      congr 1
      simp [dot,disp,b,vec]; ring
    · refine ⟨a+z,z,by simp [a],H.atoms.2.1,H.atoms.1,?_⟩
      rw [max_eq_left h]
      congr 1
      simp [dot,disp,a,vec]; ring

end Melting.Upper

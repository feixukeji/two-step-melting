import Orientation.Joint.Comparison

/-! Charge cutoffs, including hard exclusions. No cutoff on holes or displacements. -/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology ENNReal
namespace Orientation

def atom (w : Core) (β : ℝ) (m : T) :=
  if w m = ⊤ then 0 else exp (-β * (w m).toReal)

def alphabet (n : ℕ) : Finset T :=
  Finset.Icc (-(n:ℤ)) (n:ℤ) ×ˢ Finset.Icc (-(n:ℤ)) (n:ℤ)

lemma alphabet_zero (n : ℕ) : (0 : T) ∈ alphabet n := by simp [alphabet]

lemma alphabet_neg (n : ℕ) (m : T) : -m ∈ alphabet n ↔ m ∈ alphabet n := by
  simp only [alphabet,Finset.mem_product,Finset.mem_Icc,Prod.fst_neg,Prod.snd_neg]
  omega

lemma alphabet_exhausts (m : T) : ∀ᶠ n in atTop, m ∈ alphabet n := by
  filter_upwards [eventually_ge_atTop (m.1.natAbs + m.2.natAbs)] with n hn
  simp only [alphabet,Finset.mem_product,Finset.mem_Icc]
  omega

def retained (Λ : Region) (D : Finset T) (p : Sample Λ) : Prop :=
  ∀ f ∈ faces Λ, q (fill Λ 0 p) f ∈ D

def truncated (Λ : Region) (w : Core) (β : ℝ) (D : Finset T) (p : Sample Λ) :=
  exp (-β * elastic Λ 0 0 (fill Λ 0 p)) *
    ∏ f ∈ faces Λ, if q (fill Λ 0 p) f ∈ D then atom w β (q (fill Λ 0 p) f) else 0

lemma weight_factor (Λ : Region) (w : Core) (β : ℝ) (s : State) :
    weight Λ w β 0 0 s =
      exp (-β * elastic Λ 0 0 s) * ∏ f ∈ faces Λ, atom w β (q s f) := by
  classical
  unfold weight
  split
  next h =>
    have hh : ¬ ∀ f ∈ faces Λ, w (q s f) ≠ ⊤ := fun hf => ENNReal.sum_ne_top.mpr hf h
    push Not at hh
    obtain ⟨i,hi,ht⟩ := hh
    rw [Finset.prod_eq_zero hi (by simp [atom,ht]),mul_zero]
  next h =>
    have hh := ENNReal.sum_ne_top.mp h
    rw [cores,ENNReal.toReal_sum hh,mul_add,exp_add,Finset.mul_sum,exp_sum]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by simp [atom,hh i hi]

lemma truncated_eq (Λ : Region) (w : Core) (β : ℝ) (D : Finset T) (p : Sample Λ) :
    truncated Λ w β D p = {p | retained Λ D p}.indicator (density Λ w β 0 0 0) p := by
  unfold truncated
  by_cases hp : retained Λ D p
  · rw [Set.indicator_of_mem hp,density,weight_factor]
    congr 1
    exact Finset.prod_congr rfl fun f hf => ite_eq_left (hp f hf)
  · rw [Set.indicator_of_notMem hp]
    unfold retained at hp
    push Not at hp
    obtain ⟨i,hi,h⟩ := hp
    rw [Finset.prod_eq_zero hi (ite_eq_right h),mul_zero]

lemma retained_measurable (Λ : Region) (D : Finset T) :
    MeasurableSet {p | retained Λ D p} := by
  have h : {p | retained Λ D p} = Prod.fst ⁻¹' {m | retained Λ D (m,0)} := rfl
  rw [h]
  exact measurable_fst (Set.to_countable _).measurableSet

lemma retained_eventually (Λ : Region) (p : Sample Λ) :
    ∀ᶠ n in atTop, retained Λ (alphabet n) p :=
  (eventually_all_finset (faces Λ)).mpr fun f _ => alphabet_exhausts (q (fill Λ 0 p) f)

variable {Λ : Region} {w : Core} {w₀ β : ℝ}

lemma truncated_integral {g : Sample Λ → ℝ}
    (hg : Integrable (fun p => density Λ w β 0 0 0 p * g p) (reference Λ)) :
    Tendsto (fun n => ∫ p, truncated Λ w β (alphabet n) p * g p ∂reference Λ)
      atTop (𝓝 (∫ p, density Λ w β 0 0 0 p * g p ∂reference Λ)) := by
  let F (p : Sample Λ) := density Λ w β 0 0 0 p * g p
  let S (n : ℕ) := {p | retained Λ (alphabet n) p}
  have heq (n : ℕ) (p : Sample Λ) : truncated Λ w β (alphabet n) p * g p =
      (S n).indicator F p := by
    rw [truncated_eq,Set.indicator_mul_left]
  simp_rw [heq]
  apply tendsto_integral_of_dominated_convergence (fun p => ‖F p‖)
  · exact fun n => (hg.indicator (retained_measurable _ _)).aestronglyMeasurable
  · exact hg.norm
  · exact fun n => Eventually.of_forall fun p => by by_cases hp : p ∈ S n <;> simp [hp]
  · apply Eventually.of_forall
    intro p
    apply tendsto_const_nhds.congr'
    filter_upwards [retained_eventually Λ p] with n hn
    exact (Set.indicator_of_mem (show p ∈ S n from hn) F).symm

theorem remove_cutoff (hw : admissibleCore w₀ w) (hb : 0 < β)
    (s : Edge → ℝ) (h : Face → V) (b : ℝ)
    (hc : ∀ n, 0 ≤ ∫ p, truncated Λ w β (alphabet n) p *
      (cos (jointObs Λ s h (fill Λ 0 p)) - b) ∂reference Λ) :
    b ≤ gibbs Λ w β (fun z => cos (jointObs Λ s h z)) := by
  have hg : Controlled Λ (jointObs Λ s h) :=
    (Controlled.edge _ _).sub (Controlled.face _ _)
  have hi : Integrable (fun p => density Λ w β 0 0 0 p *
      cos (jointObs Λ s h (fill Λ 0 p))) (reference Λ) := by
    simpa only [one_mul] using hg.cosine hw hb 1
  have hi' := (integrable_density Λ 0 0 0 hw hb).mul_const b
  have hh := truncated_integral (w := w) (β := β)
    (g := fun p => cos (jointObs Λ s h (fill Λ 0 p)) - b)
    (by simp_rw [mul_sub]; exact hi.sub hi')
  have hl := ge_of_tendsto hh (Eventually.of_forall hc)
  simp_rw [mul_sub] at hl
  rw [integral_sub hi hi',integral_mul_const,sub_nonneg,mul_comm _ b] at hl
  exact (le_div_iff₀ (mass_pos Λ 0 0 0 hw hb (vacuum_allowed hw))).mpr hl

end Orientation

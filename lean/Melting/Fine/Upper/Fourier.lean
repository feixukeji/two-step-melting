import Melting.Fine.Upper.Series
import Melting.Fine.Strain.Partition

/-! Periodization and the interior conservation law for unpinned slips. -/
noncomputable section
open Orientation Finset MeasureTheory Real
open Melting.Upper.Block
open Melting.Upper (link site_shift lifts)
open Melting.Hot (pref coeff direct unitPhase phase_norm phase_add phase_integer)
open scoped Classical
namespace Melting.Fine.Upper

def cast (v : T) : V := (v.1,v.2)
def direct2 (r : ℝ) (F X : V) (m : T) :=
  (exp (-π*r*((X.1-m.1)^2+(X.2-m.2)^2)) : ℂ) * unitPhase (dot F (X-cast m))
def coeff2 (r : ℝ) (F : V) (n : T) := exp (-(π/r)*(((n.1:ℝ)-F.1)^2+(n.2-F.2)^2))

variable {Λ : Region} {r : ℝ}
lemma pref_real (hr : 0 < r) : pref r = ((1 / r ^ (1/2:ℝ) : ℝ) : ℂ) := by
  rw [Hot.pref,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_cpow hr.le]
  push_cast; rfl

lemma coeff2_eq (r : ℝ) (F : V) (n : T) : coeff2 r F n =
    coeff r F.1 n.1 * coeff r F.2 n.2 := by
  simp [coeff2,Hot.coeff,← exp_add,mul_add,neg_div]

lemma coeff2_sum (hr : 0 < r) (hu : r ≤ π) (F : V) : Summable (coeff2 r F) := by
  have h (x) : Summable (coeff r x) := by
    simpa [show ∀ n, |coeff r x n| = coeff r x n from fun _ => abs_of_pos (exp_pos _)]
      using (Hot.scalar_summable hr hu x 0).norm
  exact ((h F.1).mul_of_nonneg (h F.2) (fun _ => exp_nonneg _) (fun _ => exp_nonneg _)).congr
    fun n => (coeff2_eq _ _ n).symm

lemma direct2_sum (hr : 0 < r) (F X : V) : Summable (direct2 r F X) := by
  apply Summable.of_norm_bounded (Strain.atom_sum (mul_pos pi_pos hr) X)
  intro m
  rw [direct2,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),Strain.atom,neg_mul]

lemma direct2_eval (hr : 0 < r) (hu : r ≤ π) (F X : V) :
    (∫ m, direct2 r F X m ∂Measure.count) =
      pref r ^ 2 * ∑' n, (coeff2 r F n : ℂ) * unitPhase (pair n X) := by
  have he : (∑' m, direct2 r F X m) =
      (∑' m, direct r F.1 X.1 m) * (∑' m, direct r F.2 X.2 m) := by
    rw [← (Equiv.neg T).tsum_eq (direct2 r F X),
      tsum_mul_tsum_of_summable_norm (Hot.direct_sum hr _ _).norm (Hot.direct_sum hr _ _).norm]
    apply tsum_congr
    intro m
    simp only [Equiv.neg_apply,direct2,Hot.direct,dot,cast,Prod.fst_neg,Prod.snd_neg,
      Int.cast_neg,Prod.fst_sub,Prod.snd_sub,sub_neg_eq_add,mul_add (-π*r),exp_add,
      Complex.ofReal_mul,phase_add,add_comm X.1,add_comm X.2]
    ring
  rw [Hot.count_tsum (direct2_sum hr F X),he,Hot.periodize hr,Hot.periodize hr,
    mul_mul_mul_comm,← pow_two,tsum_mul_tsum_of_summable_norm
      (Hot.scalar_summable hr hu _ _).norm (Hot.scalar_summable hr hu _ _).norm]
  congr 1
  apply tsum_congr
  intro n
  rw [coeff2_eq,pair,phase_add,Complex.ofReal_mul]; ring

lemma product_series {I : Type} [Fintype I] (f : I → T → ℂ) (hs : ∀ i, Summable (f i)) :
    (∏ i, ∑' n, f i n) = ∑' j : I → T, ∏ i, f i (j i) := by
  have hi (i) : Integrable (f i) Measure.count := integrable_count_iff.mpr (hs i).norm
  have ht := Integrable.fintype_prod hi
  rw [← count_pi I] at ht
  rw [← Hot.count_tsum (integrable_count_iff.mp ht).of_norm,count_pi I,
    integral_fintype_prod_eq_prod f]
  exact prod_congr rfl fun i _ => (Hot.count_tsum (hs i)).symm

def amp (r : ℝ) (F : Edge → V) (j : Slip Λ) := ∏ i : ↥(edges Λ), coeff2 r (F i) (j i)
lemma amp_nn (r F) (j : Slip Λ) : 0 ≤ amp r F j := prod_nonneg fun _ _ => (exp_pos _).le
lemma amp_sum (hr : 0 < r) (hu : r ≤ π) (F) : Summable (amp (Λ := Λ) r F) := by
  have hi : Integrable (amp (Λ := Λ) r F) Measure.count := independent
    (p := fun i : ↥(edges Λ) => coeff2 r (F i))
    (fun _ => integrable_count_iff.mpr (coeff2_sum hr hu _).norm)
  exact (integrable_count_iff.mp hi).of_norm
lemma amp_eq (r F) (j : Slip Λ) : amp r F j = shifted (edges Λ) (π/r) F (spread j) := by
  rw [shifted,← prod_attach (edges Λ)]
  simp [amp,univ_eq_attach,coeff2,spread]

lemma entry_sum (hr : 0 < r) (hu : r ≤ π) (F) :
    Summable (entry Λ (shifted (edges Λ) (π/r) F)) := by
  refine ((spread_inj Λ).summable_iff (f := entry Λ (shifted (edges Λ) (π/r) F)) ?_).mp ?_
  · intro j hj
    exact ite_eq_right (fun h => hj ⟨_,spread_id j h.1⟩)
  apply Summable.of_nonneg_of_le _ _ (amp_sum hr hu F)
  · intro j; unfold Function.comp entry; split; exact shifted_nn _ _ _ _; exact le_rfl
  · intro j
    simp only [Function.comp_apply,entry,← amp_eq]
    split; exact le_rfl; exact amp_nn _ _ _

def mode (j : Flow) (z : Disp Λ) := ∑ e ∈ edges Λ, pair (j e) (link z e)
lemma mode_add (j : Flow) (z w : Disp Λ) : mode j (z+w) = mode j z + mode j w := by
  simp [mode,pair,Strain.link_add,mul_add,sum_add_distrib]; ring
lemma mode_smul (j : Flow) (c : ℝ) (z : Disp Λ) : mode j (c • z) = c*mode j z := by
  have hz (x) : zeroExtend (c • z) x = c • zeroExtend z x := by
    unfold zeroExtend; split <;> simp
  rw [mode,mode,mul_sum]
  exact sum_congr rfl fun _ _ => by simp [link,hz,pair]; ring

lemma annihilate (j : Flow) :
    (∫ z in cell Λ, unitPhase (mode j z)) = if Balanced Λ (edges Λ) j then 1 else 0 := by
  split
  next h =>
    have he (z : Disp Λ) : mode j z = 0 := h z
    simp [he,Measure.real,volume_cell]
  next h =>
    unfold Balanced at h
    push Not at h
    obtain ⟨z,hz⟩ := h
    let y := (1/2 / mode j z) • z
    have hy : unitPhase (mode j y) = -1 := by
      rw [show mode j y = 1/2 from (mode_smul _ _ _).trans (div_mul_cancel₀ _ hz),
        Hot.unitPhase,show 2*π*(1/2) = π by ring,Complex.exp_pi_mul_I]
    have hp : Melting.Upper.PeriodicSites (fun z : Disp Λ => unitPhase (mode j z)) := by
      intro m v
      have ht (x) : zeroExtend (lifts Λ m) x = cast (zeroExtend m x) := by
        unfold zeroExtend; split
        · rfl
        · simp [cast]; rfl
      have h₁ : ∃ k : ℤ, mode j (lifts Λ m) = k := by
        refine ⟨∑ e ∈ edges Λ, ((j e).1*((zeroExtend m (head e)).1-(zeroExtend m (tail e)).1) +
          (j e).2*((zeroExtend m (head e)).2-(zeroExtend m (tail e)).2)),?_⟩
        simp [mode,link,ht,cast,pair]
      obtain ⟨k,hk⟩ := h₁
      dsimp only
      rw [mode_add,hk,phase_add,phase_integer,one_mul]
    have he := site_shift hp y
    simp only [mode_add,phase_add,hy,neg_one_mul,integral_neg] at he
    exact neg_eq_self.mp he

end Melting.Fine.Upper

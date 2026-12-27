import Melting.Section

noncomputable section
open Orientation Real
namespace Melting

variable {Λ : Region} {w E : ℝ}

lemma action_nonneg (Λ : Region) (hw : 0 < w) (hE : 0 < E) (X s) :
    0 ≤ action Λ w E X s := by
  exact add_nonneg (add_nonneg (by positivity)
    (mul_nonneg hw.le (Finset.sum_nonneg fun _ _ => sq_nonneg' _))) (by positivity)

theorem definite (hΛ : IsBox Λ) (hw : 0 < w) (hE : 0 < E)
    (X : Edge → V) (s : Edge → ℝ)
    (hx : ∀ e, e ∉ edges Λ → X e = 0) (hs : ∀ e, e ∉ free Λ → s e = 0)
    (ha : action Λ w E X s = 0) : X = 0 ∧ s = 0 := by
  have hq : 0 ≤ ∑ f ∈ faces Λ, Orientation.sq (localQ X s f) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg' _
  unfold action at ha
  obtain ⟨h,hc⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp ha
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
    ((mul_eq_zero.mp hc).resolve_left hE.ne')
  obtain ⟨hp,hb⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp h
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg' _).mp
    ((mul_eq_zero.mp hb).resolve_left hw.ne')
  have h₃ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
    ((div_eq_zero_iff.mp hp).resolve_right (by norm_num))
  have hz := closed_on_section hΛ s hs (fun f hf => sq_eq_zero_iff.mp (h₁ f hf))
  subst s
  refine ⟨rigid (edges Λ) X hx ?_ ?_,rfl⟩
  · intro e
    by_cases he : e ∈ edges Λ
    · exact sq_eq_zero_iff.mp (h₃ e he)
    · simp [P,dot,hx e he]
  · intro f
    by_cases hf : f ∈ faces Λ
    · have hh := sq_eq_zero.mp (h₂ f hf)
      have hc0 : curl (0 : Edge → ℝ) f = 0 := by simp [curl]
      simpa [localQ,hc0] using hh
    · exact inactive_curl X hx f hf

abbrev Reals (Λ : Region) := (BondArray Λ × (↥(free Λ) → ℝ)) × Disp Λ
def realB (z : Reals Λ) := d (fun x => cart (zeroExtend z.2 x)) - embed z.1.1
def realS (z : Reals Λ) (e : Edge) := if h : e ∈ free Λ then z.1.2 ⟨e,h⟩ else 0
def augmented (w E : ℝ) (z : Reals Λ) := action Λ w E (realB z) (realS z) + ‖z.2‖^2

lemma augmented_zero (hΛ : IsBox Λ) (hw : 0 < w) (hE : 0 < E) (z : Reals Λ)
    (h : augmented w E z = 0) : z = 0 := by
  obtain ⟨ha,hz⟩ := (add_eq_zero_iff_of_nonneg (action_nonneg Λ hw hE _ _) (sq_nonneg _)).mp h
  have hu := norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  have hb : realB z = -embed z.1.1 := by
    funext e
    have hv (x) : cart (zeroExtend z.2 x) = 0 := by simp [hu,zeroExtend,cart]
    simp [realB,d,hv]
  obtain ⟨hX,hS⟩ := definite hΛ hw hE _ _ (fun e he => by simp [hb,embed,he])
    (fun e he => by simp [realS,he]) ha
  rw [hb,neg_eq_zero] at hX
  refine Prod.ext (Prod.ext ?_ ?_) hu
  · funext i
    apply cart_eq_zero
    simpa [embed,i.property] using congrFun hX i.val
  · funext i
    simpa [realS,i.property] using congrFun hS i.val

lemma continuous_augmented (Λ : Region) (w E : ℝ) :
    Continuous (augmented (Λ := Λ) w E) := by
  have hB (e) : Continuous fun z : Reals Λ => realB z e := by
    have hz (x) : Continuous fun z : Reals Λ => cart (zeroExtend z.2 x) := by
      unfold zeroExtend
      split <;> unfold cart <;> fun_prop
    have he : Continuous fun z : Reals Λ => embed z.1.1 e := by
      unfold embed
      split
      · unfold cart; fun_prop
      · exact continuous_const
    exact ((hz _).sub (hz _)).sub he
  have hs (e) : Continuous fun z : Reals Λ => realS z e := by
    unfold realS
    split <;> fun_prop
  have hc (f) : Continuous fun z : Reals Λ => curl (realS z) f := by
    unfold curl; split <;> fun_prop
  have hb (f) : Continuous fun z : Reals Λ =>
      curl (fun e => realB z e + realS z e • lat (R (head e))) f := by
    unfold curl; split <;> fun_prop
  have hq (f) : Continuous fun z : Reals Λ => localQ (realB z) (realS z) f :=
    (hb f).neg.add ((hc f).smul continuous_const)
  unfold augmented action P Orientation.sq dot
  refine Continuous.add (Continuous.add (Continuous.add ?_ (continuous_const.mul ?_)) (continuous_const.mul ?_)) (continuous_snd.norm.pow 2)
  · apply Continuous.div_const
    apply continuous_finsetSum
    intro i _
    exact ((continuous_const.mul (hB i).fst).add (continuous_const.mul (hB i).snd)).pow 2
  · apply continuous_finsetSum
    intro i _
    exact ((hq i).fst.mul (hq i).fst).add ((hq i).snd.mul (hq i).snd)
  · exact continuous_finsetSum _ (fun i _ => (hc i).pow 2)

lemma curl_scale {M : Type} [AddCommGroup M] [Module ℝ M] (X : Edge → M) (t : ℝ) (f) :
    curl (t • X) f = t • curl X f := by
  unfold curl
  split <;> simp only [Pi.smul_apply,smul_add,smul_sub]

lemma augmented_scale (w E t : ℝ) (z : Reals Λ) :
    augmented w E (t • z) = t^2 * augmented w E z := by
  have hB : realB (t • z) = t • realB z := by
    have hz (x) : cart (zeroExtend (t • z).2 x) = t • cart (zeroExtend z.2 x) := by
      unfold zeroExtend
      split <;> ext <;> simp [cart] <;> ring
    have he (e) : embed (t • z).1.1 e = t • embed z.1.1 e := by
      unfold embed
      split <;> ext <;> simp [cart] <;> ring
    funext e
    simp only [realB,d,Pi.sub_apply,Pi.smul_apply,hz,he,smul_sub]
  have hs : realS (t • z) = t • realS z := by
    funext e; unfold realS; simp only [Pi.smul_apply]; split <;> simp
  have hq (f) : localQ (t • realB z) (t • realS z) f = t • localQ (realB z) (realS z) f := by
    have hv : (fun e => (t • realB z) e + (t • realS z) e • lat (R (head e))) =
        t • (fun e => realB z e + realS z e • lat (R (head e))) := by
      funext e; simp only [Pi.smul_apply, smul_add, smul_eq_mul, mul_smul]
    unfold localQ
    rw [hv,curl_scale,curl_scale,smul_add,smul_neg,smul_eq_mul,mul_smul]
  have hp (e) : P (t • realB z) e ^ 2 = t^2 * P (realB z) e ^ 2 := by
    simp [P,dot]; ring
  have hQ (v : V) : Orientation.sq (t • v) = t^2 * Orientation.sq v := by simp [Orientation.sq,dot]; ring
  unfold augmented action
  rw [hB,hs]
  simp only [hp,hq,hQ,curl_scale,smul_eq_mul,mul_pow,← Finset.mul_sum,
    Prod.smul_snd,norm_smul,Real.norm_eq_abs,sq_abs]
  ring

theorem coercivity (hΛ : IsBox Λ) (hw : 0 < w) (hE : 0 < E) :
    ∃ k : ℝ, 0 < k ∧ ∀ z : Reals Λ, k * ‖z‖^2 ≤ augmented w E z := by
  obtain ⟨k,hk,hm⟩ := (isCompact_sphere (0 : Reals Λ) 1).exists_forall_le'
    (continuous_augmented Λ w E).continuousOn (a := 0) (by
      intro z hz
      apply lt_of_le_of_ne (add_nonneg (action_nonneg Λ hw hE _ _) (sq_nonneg _))
      intro he
      have h := augmented_zero hΛ hw hE z he.symm
      simp [h] at hz)
  refine ⟨k,hk,fun z => ?_⟩
  by_cases hz : z = 0
  · rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact add_nonneg (action_nonneg Λ hw hE _ _) (sq_nonneg _)
  have hn := norm_ne_zero_iff.mpr hz
  have h := hm (‖z‖⁻¹ • z) (by simp [norm_smul,hn])
  rw [augmented_scale,inv_pow,inv_mul_eq_div] at h
  exact (le_div_iff₀ (by positivity)).mp h

end Melting

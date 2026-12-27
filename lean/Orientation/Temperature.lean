import Orientation.Reduction

/-! Uniform choice of the temperature threshold. -/
noncomputable section
open Real
namespace Orientation

lemma beta_threshold (c δ T : ℝ) (hc : 0 < c) (hd : 0 < δ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ l β : ℝ, 0 < l → l ≤ 1 →
      C₀ * l⁻¹ * log (2/l) ≤ β →
      0 < β ∧ T ≤ l * β ∧ β * exp (-c*l*β) ≤ δ := by
  let R := 2/(δ*c)
  let A := |T| + 2*R/c
  have hr : 0 < R := by unfold R; positivity
  have ha : 0 < A := by unfold A; positivity
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  let C₀ := A / log 2 + 2/c
  have hC : 0 < C₀ := by unfold C₀; positivity
  refine ⟨C₀,hC,fun l β hl h1 ht => ?_⟩
  have hl₂ : 2 ≤ 2/l := (le_div_iff₀ hl).mpr (by linarith)
  have hm := log_le_log (by norm_num) hl₂
  have hp := h₂.trans_le hm
  have hb : 0 < β := lt_of_lt_of_le (by positivity) ht
  have ht' : A + 2/c * log (2/l) ≤ l*β := by
    calc
      _ ≤ A / log 2 * log (2/l) + 2/c * log (2/l) := by
        apply add_le_add_left
        exact le_trans (div_mul_cancel₀ A h₂.ne').symm.le
          (mul_le_mul_of_nonneg_left hm (by positivity))
      _ = l * (C₀ * l⁻¹ * log (2/l)) := by unfold C₀; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ht hl.le
  refine ⟨hb,?_,?_⟩
  · have h : T ≤ A := (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
    exact h.trans ((le_add_of_nonneg_right (by positivity)).trans ht')
  have hu : R + log (2/l) ≤ c*l*β/2 := by
    have hh : 2*R/c + 2/c * log (2/l) ≤ l*β :=
      le_trans (add_le_add_left (le_add_of_nonneg_left (abs_nonneg T)) _) ht'
    field_simp at hh
    linarith
  have he : R * (2/l) ≤ exp (c*l*β/2) := by
    apply le_trans _ (exp_le_exp.mpr hu)
    rw [exp_add,exp_log (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp R]) (by positivity)
  rw [neg_mul,neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  calc
    β ≤ 2 * β := by linarith
    _ = δ * ((c*l*β/2) * (R * (2/l))) := by unfold R; field_simp
    _ ≤ δ * (exp (c*l*β/2) * exp (c*l*β/2)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith [add_one_le_exp (c*l*β/2)])
        he (by positivity) (by positivity)) hd.le
    _ = _ := by rw [← exp_add,add_halves]

/-- A single remaining characteristic-function statement for the distortion,
orientation and real charge bounds. The extension in this statement is PB. -/
def Concentration : Prop :=
  ∃ K C c T : ℝ, 0 < K ∧ 0 < C ∧ 0 < c ∧
    ∀ w₀ w, admissibleCore w₀ w → ∀ β : ℝ, 0 < β → T ≤ min 1 w₀ * β →
    ∀ Λ : Region, Λ.Nonempty →
      JointBound Λ (gibbs Λ w β) K β (C * exp (-c * min 1 w₀ * β))

theorem finite_of_concentration (h : Concentration) :
    ∃ C₀ C c : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < c ∧
    ∀ w₀ w, admissibleCore w₀ w →
    let l := min 1 w₀
    ∀ β : ℝ, C₀ * l⁻¹ * log (2/l) ≤ β → ∀ Λ : Region, Λ.Nonempty →
    let E := gibbs Λ w β
    Normalized Λ w β ∧ EdgeBound E C β ∧ OrientationBound E C β ∧
      ChargeBound E (C * exp (-c*l*β)) := by
  obtain ⟨K,B,c,T,hK,hB,hc,hj⟩ := h
  obtain ⟨C₀,h₀,hth⟩ := beta_threshold c (K/B) T hc (by positivity)
  let C := 336*K + B
  refine ⟨C₀,C,c,h₀,by unfold C; positivity,hc,?_⟩
  intro w₀ w hw l β ht Λ hn E
  obtain ⟨hb,hT,he⟩ := hth l β (lt_min zero_lt_one hw.1) (min_le_left _ _) ht
  let ε := B * exp (-c*l*β)
  have he' : ε/2 ≤ K/β := by
    rw [le_div_iff₀ hb]
    unfold ε
    linarith [(le_div_iff₀ hB).mp he]
  have hJ := hj w₀ w hw β hb hT Λ hn
  obtain ⟨hedge,hor⟩ := order_of_joint hw hb hK.le he' hJ
  have hq := charge_of_joint hw hb (by positivity) hJ
  have h₁ : 28*K/β ≤ C/β := div_le_div_of_nonneg_right (by unfold C; linarith) hb.le
  have h₂ : 336*K/β ≤ C/β := div_le_div_of_nonneg_right (by unfold C; linarith) hb.le
  refine ⟨normalized Λ hw hb,?_,?_,?_⟩
  · intro D G
    exact (hedge D G).trans (mul_le_mul_of_nonneg_right h₁
      (Finset.sum_nonneg fun _ _ => sq_nonneg' _))
  · intro x y
    obtain ⟨hx,hy,hxy⟩ := hor x y
    exact ⟨hx.trans h₂,(sub_le_sub_left h₂ _).trans hy,(sub_le_sub_left h₂ _).trans hxy⟩
  · intro D g
    have hn' : 0 ≤ dualSq D g := finsum_nonneg fun _ => sq_nonneg' _
    exact (hq D g).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show B ≤ C by unfold C; linarith) (exp_nonneg _)) hn')

end Orientation

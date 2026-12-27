import Melting.Coercive

noncomputable section
open Orientation MeasureTheory Real
namespace Melting

variable {Λ : Region} {w E β : ℝ}

def castDraw (t : Draw Λ) : Reals Λ :=
  ((asReal t.1.1,fun i => t.1.2 i),t.2)
def encode (m : Discrete Λ) : (↥(edges Λ) ⊕ ↥(free Λ)) → T :=
  Sum.elim m.1 (fun i => (m.2 i,0))

lemma encode_inj (Λ : Region) : Function.Injective (encode (Λ := Λ)) := by
  intro m n h
  exact Prod.ext (funext fun i => congrFun h (.inl i))
    (funext fun i => congrArg Prod.fst (congrFun h (.inr i)))

lemma encode_bound (t : Draw Λ) : ‖encode t.1‖ ≤ ‖castDraw t‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  rintro (i|i)
  · change ‖t.1.1 i‖ ≤ _
    exact (norm_le_pi_norm t.1.1 i).trans ((asReal_norm t.1.1).ge.trans
      ((norm_fst_le (castDraw t).1).trans (norm_fst_le _)))
  · have h : ‖encode t.1 (.inr i)‖ = ‖(castDraw t).1.2 i‖ := by
      simp [encode,Prod.norm_def,Int.norm_eq_abs,castDraw]
    rw [h]
    exact (norm_le_pi_norm (castDraw t).1.2 i).trans
      ((norm_snd_le (castDraw t).1).trans (norm_fst_le _))

lemma augmented_cast (w E : ℝ) (t : Draw Λ) :
    augmented w E (castDraw t) = energy Λ w E (draw Λ 0 t) + ‖t.2‖^2 := by
  have hb : realB (castDraw t) = B (draw Λ 0 t).1 := by
    funext e
    by_cases he : e ∈ edges Λ
    · simp [realB,castDraw,B,d,Orientation.u,draw,fill,zeroExtend,embed,he,asReal,lat]
    · simp [realB,castDraw,B,d,Orientation.u,draw,fill,zeroExtend,embed,he]
  have hs : realS (castDraw t) = fun e => ((draw Λ 0 t).2 e : ℝ) := by
    funext e
    by_cases he : e ∈ free Λ <;> simp [realS,castDraw,draw,he]
  rw [augmented,hb,hs]; rfl

lemma measurable_ρ (Λ : Region) (w E β : ℝ) (z : Config) : Measurable (ρ Λ w E β z) := by
  apply measurable_from_prod_countable_right
  intro m
  have hb (e) : Continuous fun v : Disp Λ => B (draw Λ z (m,v)).1 e :=
    continuous_B Λ z.1 m.1 e
  let s := fun e => ((draw Λ z (m,0)).2 e : ℝ)
  have hq (f) : Continuous fun v : Disp Λ => localQ (B (draw Λ z (m,v)).1) s f := by
    unfold localQ
    apply Continuous.add _ continuous_const
    apply Continuous.neg
    unfold curl
    split <;> fun_prop
  apply Continuous.measurable
  change Continuous fun v : Disp Λ => exp (-β * action Λ w E (B (draw Λ z (m,v)).1) s)
  unfold action P Orientation.sq dot
  apply Continuous.rexp
  apply continuous_const.mul
  refine Continuous.add (Continuous.add ?_ (continuous_const.mul ?_)) continuous_const
  · apply Continuous.div_const
    apply continuous_finsetSum
    intro i _
    exact ((continuous_const.mul (hb i).fst).add (continuous_const.mul (hb i).snd)).pow 2
  · apply continuous_finsetSum
    intro i _
    exact ((hq i).fst.mul (hq i).fst).add ((hq i).snd.mul (hq i).snd)

theorem integrable_ρ (hΛ : IsBox Λ) (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) :
    Integrable (ρ Λ w E β 0) (ref Λ) := by
  obtain ⟨k,hk,hm⟩ := coercivity hΛ hw hE
  have hs := slipTail (↥(edges Λ) ⊕ ↥(free Λ)) (β*k) β 0 (by positivity) 0
  rw [integrable_count_iff] at hs
  have ht : Integrable (fun m : Discrete Λ => exp (β - β*k * ‖encode m‖^2))
      Measure.count := by
    rw [integrable_count_iff]
    simpa [Function.comp_def] using hs.comp_injective (encode_inj Λ)
  refine (ht.comp_fst (volume.restrict (cell Λ))).mono'
    (measurable_ρ _ _ _ _ _).aestronglyMeasurable ?_
  have hc : ∀ᵐ t ∂ref Λ, t.2 ∈ cell Λ :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (cell_measurable Λ))
  filter_upwards [hc] with t hz
  have h := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (encode_bound t) 2) hk.le).trans (hm _)
  rw [augmented_cast] at h
  have hh : k * ‖encode t.1‖^2 ≤ energy Λ w E (draw Λ 0 t) + 1 := by
    linarith only [h,pow_le_pow_left₀ (norm_nonneg _) (norm_cell hz) 2]
  unfold ρ weight
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hh hb.le]

theorem massAt_pos (hΛ : IsBox Λ) (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) :
    0 < massAt Λ w E β 0 := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le)
    (integrable_ρ hΛ hw hE hb)).mpr
  apply lt_of_lt_of_le (b := ref Λ ({0} ×ˢ Set.univ))
  · simp [ref,Measure.prod_prod,volume_cell]
  exact measure_mono fun t _ => (exp_pos _).ne'

theorem normalized (hΛ : IsBox Λ) (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) :
    Integrable (ρ Λ w E β 0) (ref Λ) ∧ 0 < partition Λ w E β :=
  ⟨integrable_ρ hΛ hw hE hb, mul_pos (by positivity) (massAt_pos hΛ hw hE hb)⟩

end Melting

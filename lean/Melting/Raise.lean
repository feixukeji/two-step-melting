import Melting.BondMean

noncomputable section
open Orientation Real MeasureTheory
namespace Melting.Hot

variable {Λ : Region} {x y : T} {r a : ℝ} {k : V}

def xyz (e : ↥(edges Λ)) (j : Fin 3) : Bonds Λ →ₗ[ℝ] ℝ where
  toFun z := if j = 0 then (z e).1.1 else if j = 1 then (z e).1.2 else (z e).2
  map_add' := by intros; split_ifs <;> simp
  map_smul' := by intros; split_ifs <;> simp

def diagForm (Λ : Region) (r : ℝ) : QuadraticForm ℝ (Bonds Λ) :=
  (π*r) • ∑ e, ∑ j, QuadraticMap.linMulLin (xyz e j) (xyz e j)

lemma diag_eval (r : ℝ) (z : Bonds Λ) : diagForm Λ r z = π*r*total3 z := by
  simp [diagForm,Fin.sum_univ_three,xyz,total3,sq3,pow_two]

def functional (Λ : Region) (F : Edge → Offset) : Bonds Λ →ₗ[ℝ] ℝ where
  toFun z := ∑ i : ↥(edges Λ), dot3 (F i) (z i)
  map_add' := by
    intros; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp [dot3]; ring
  map_smul' := by
    intros; rw [RingHom.id_apply,smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp [dot3]; ring

lemma insertion_eq (x y : T) (k : V) (a : ℝ) (z : Sites Λ) :
    insertion x y k a z = mode x y k a 0 z := by simp [mode,pairing]

def testHom (Λ : Region) (F : Edge → Offset) (x y : T) (k : V) (a : ℝ) :
    Ensemble Λ →+ ℝ where
  toFun := test F x y k a
  map_zero' := by simp [test,insertion_eq,dot3]
  map_add' u v := by
    change 2*π*(functional Λ F (Y Λ (u+v)) + insertion x y k a (u.2+v.2)) =
      2*π*(functional Λ F (Y Λ u) + insertion x y k a u.2) +
      2*π*(functional Λ F (Y Λ v) + insertion x y k a v.2)
    simp_rw [insertion_eq,map_add]; ring

theorem test_char (Λ : Region) (F : Edge → Offset) (x y : T) (h : WithPeriod k a) :
    Character (shiftPair Λ).range (testHom Λ F x y k a) := by
  constructor
  · have ht : Continuous (fun z : Ensemble Λ => 2*π*
        (functional Λ F (Y Λ z) + mode x y k a 0 z.2)) :=
      continuous_const.mul (((functional Λ F).continuous_of_finiteDimensional.comp
        (continuous_Y _)).add ((mode _ _ _ _ _).continuous_of_finiteDimensional.comp continuous_snd))
    change Measurable (test F x y k a : Ensemble Λ → ℝ)
    unfold test; simp_rw [insertion_eq]
    exact ht.measurable
  · rintro _ ⟨m,rfl⟩
    obtain ⟨n,hn⟩ := mode_int h x y 0 m
    refine ⟨n,?_⟩
    change 2*π*(functional Λ F (Y Λ (shiftPair Λ m)) + insertion x y k a (lifts Λ m)) = _
    rw [insertion_eq,hn,(Y_readable Λ).1 _ ⟨m,rfl⟩,map_zero,zero_add,mul_comm]

lemma mean_free (hr : 0 < r) (F : Edge → Offset) (h : WithPeriod k a)
    (hi : Integrable (gauss (independent r)) (vol Λ)) :
    mean (vol Λ) (independent r) (test F x y k a) = normalizedFree Λ r F x y k a := by
  have h₀ : freeIntegral Λ r 0 0 0 0 0 =
      ((∫ z, gauss (independent r) z ∂vol Λ : ℝ) : ℂ) := by
    rw [← integral_wave hr _ _ _ _ _ hi,← integral_complex_ofReal]
    simp [test,insertion,dot3,dot]
  let f := fun z : Ensemble Λ => (gauss (independent r) z : ℂ) *
      Complex.exp ((test F x y k a z : ℂ) * Complex.I)
  have hf : Integrable f (vol Λ) := by
    have hm : Measurable (test F x y k a : Ensemble Λ → ℝ) := (test_char Λ F x y h).meas
    apply hi.norm.mono'
    · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hi.aestronglyMeasurable).mul
        (((Complex.continuous_ofReal.measurable.comp hm).mul measurable_const).cexp.aestronglyMeasurable)
    filter_upwards with z; simp [f,Complex.norm_exp]
  have he : (freeIntegral Λ r F x y k a).re =
      ∫ z, gauss (independent r) z * cos (test F x y k a z) ∂vol Λ := by
    rw [← integral_wave hr _ _ _ _ _ hi]
    simpa [f,RCLike.re_to_complex,Complex.exp_re] using (integral_re hf).symm
  rw [normalizedFree,h₀,Complex.div_ofReal_re,he,mean]

theorem raise_to_free (hr : 0 < r) (P : QuadraticForm ℝ (Bonds Λ))
    (hp : ∀ u, 0 ≤ P u) (hu : ∀ u, P u ≤ π*r*total3 u)
    (hi : Integrable (gauss fun z => P (Y Λ z)) (vol Λ))
    (F : Edge → Offset) (h : WithPeriod k a) :
    mean (vol Λ) (fun z => P (Y Λ z)) (test F x y k a) ≤ normalizedFree Λ r F x y k a := by
  have hc := test_char Λ F x y h
  have ht := quadratic_comparison (pair_law Λ) hc (Y Λ) (Y_readable _)
    P (diagForm Λ r) hp (by simpa only [diag_eval] using hu) hi
  have hq : ∀ z : Ensemble Λ, P (Y Λ z) ≤ independent r z := fun z => hu _
  have hm : Measurable (independent r : Ensemble Λ → ℝ) := by
    obtain ⟨L,hL,he⟩ := as_squares (Y Λ) (Y_readable _) (diagForm Λ r)
      (fun u => (hp u).trans (by rw [diag_eval]; exact hu u))
    have hx : (independent r : Ensemble Λ → ℝ) = squares Finset.univ L := by
      funext z; rw [← he,diag_eval]; rfl
    rw [hx]; exact hL.measurable _
  have hj : Integrable (gauss (independent r)) (vol Λ) := by
    refine hi.mono' hm.neg.exp.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    unfold gauss
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp]
    exact neg_le_neg (hq z)
  have pos (g : Ensemble Λ → ℝ) (hg : Integrable (gauss g) (vol Λ)) :
      0 < ∫ z, gauss g z ∂vol Λ := by
    apply (integral_pos_iff_support_of_nonneg (f := gauss g) (fun _ => (exp_pos _).le) hg).mpr
    simp [Function.support,gauss,exp_ne_zero,NeZero.ne (vol Λ)]
  rw [← mean_free hr _ h hj,mean,mean,div_le_div_iff₀ (pos _ hi) (pos _ hj)]
  rw [mul_comm _ (∫ z, gauss (fun z => P (Y Λ z)) z ∂vol Λ)]
  unfold Improves at ht
  simp_rw [diag_eval] at ht
  exact ht

end Melting.Hot

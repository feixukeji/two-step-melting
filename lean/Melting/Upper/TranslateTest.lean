import Melting.Upper.Frequency

/-! The centered density and finite tests of its translates. -/
noncomputable section
open MeasureTheory Real Orientation.Joint Finset Filter
namespace Melting.Upper.Restrict

variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] {μ : Measure G} [SFinite μ] {Γ : AddSubgroup G} {f : G → ℝ}

structure Test (μ : Measure G) (Γ : AddSubgroup G) (f : G → ℝ) : Prop where
  int : Integrable f μ
  gauge : ∀ m ∈ Γ, ∀ x, f (m+x) = f x
  even : ∀ x, f (-x) = f x
  pos : Positive μ Γ f

lemma centered_test (h : CellLaw μ Γ) {q : G → ℝ} (hq : QuadraticLaw μ Γ q)
    {F : G →+ ℝ} (hf : Character Γ F) : Test μ Γ (centered μ q F) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact ((hf.int_mul hq.integrable).const_mul _).sub (hq.integrable.const_mul _)
  · intro m hm x
    obtain ⟨k,hk⟩ := hf.period m hm
    simp only [centered,gauss,wave,hq.gauge _ hm,map_add,hk]
    rw [add_comm _ (F x),cos_add_int_mul_two_pi]
  · intro x
    have hz : q 0 = 0 := by
      have hh := hq.par 0 0; simp at hh; linarith
    have he : q (-x) = q x := by
      have hh := hq.par 0 x; simp [hz] at hh; linarith
    simp [centered,gauss,wave,he]
  · intro L hl hg
    simpa only [one_mul] using centered_cos h hq hf hl hg 1

omit [SFinite μ] [MeasurableAdd₂ G] [MeasurableNeg G] in
lemma Test.translate (H : Test μ Γ f) (h : CellLaw μ Γ) (u : G)
    {L : G →+ ℝ} (hl : Measurable L) (hg : ∀ m ∈ Γ, L m = 0) :
    (∫ x, f (u+x) * cos (L x) ∂μ) = (∫ x, f x * cos (L x) ∂μ)*cos (L u) := by
  have hs : (∫ x, f x * sin (L x) ∂μ) = 0 := by
    have hinv := h.inv (fun x => f x * sin (L x))
      (fun m hm x => by simp [H.gauge _ hm,hg m hm])
    simp_rw [H.even,map_neg,sin_neg,mul_neg,integral_neg] at hinv
    exact neg_eq_self.mp hinv
  obtain ⟨hc,hi⟩ := trigonometric hl H.int
  let g := fun x => f x * cos (L x)*cos (L u) + f x * sin (L x)*sin (L u)
  have he : ∀ m ∈ Γ, ∀ x, g (m+x) = g x := by
    intro m hm x; simp [g,H.gauge m hm,hg m hm]
  have hh : (∫ x, f (u+x) * cos (L x) ∂μ) = ∫ x, g x ∂μ := by
    rw [← h.shift _ he u]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    unfold g
    dsimp only
    rw [show cos (L x) = cos (L (u+x)-L u) by rw [map_add,add_sub_cancel_left],cos_sub]
    ring
  rw [hh]
  unfold g
  rw [integral_add (hc.mul_const _) (hi.mul_const _),integral_mul_const,integral_mul_const,hs]
  ring

variable {I : Type} [Fintype I]

def shifted (f : G → ℝ) (x : I → G) (a : I → ℝ) (z : G) :=
  ∑ i, ∑ j, f (x i - x j + z) * cos (a i-a j)

omit [SFinite μ] [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem Test.shifted_int (H : Test μ Γ f) (h : CellLaw μ Γ) (x : I → G) (a : I → ℝ) :
    Integrable (shifted f x a) μ :=
  integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    (h.shiftInt _ H.gauge _ H.int).mul_const _

omit [SFinite μ] [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem Test.shifted_pos (H : Test μ Γ f) (h : CellLaw μ Γ) (x : I → G) (a : I → ℝ) :
    Positive μ Γ (shifted f x a) := by
  intro L hl hg
  let w := fun i => L (x i)
  let k := ∫ z, f z * cos (L z) ∂μ
  have hk : 0 ≤ k := H.pos _ hl hg
  have ht (i j : I) : Integrable (fun z => f (x i-x j+z)*cos (a i-a j)*cos (L z)) μ :=
    (trigonometric hl ((h.shiftInt _ H.gauge _ H.int).mul_const _)).1
  have he (i j : I) :
      (∫ z, f (x i-x j+z)*cos (a i-a j)*cos (L z) ∂μ) =
      k/2 * (cos ((w+a) i-(w+a) j) + cos ((w-a) i-(w-a) j)) := by
    simp_rw [mul_right_comm (f _) (cos (a i-a j)) (cos (L _)),integral_mul_const]
    rw [H.translate h _ hl hg,map_sub]
    change k * cos (w i-w j) * cos (a i-a j) = _
    rw [show (w+a) i-(w+a) j = (w i-w j)+(a i-a j) by simp; ring,
      show (w-a) i-(w-a) j = (w i-w j)-(a i-a j) by simp; ring,cos_add,cos_sub (w i-w j)]
    ring
  unfold shifted
  simp_rw [sum_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ht i j))]
  simp_rw [integral_finsetSum _ (fun j _ => ht _ j),he,← mul_sum,sum_add_distrib]
  have hp (b : I → ℝ) : 0 ≤ ∑ i, ∑ j, cos (b i-b j) := by
    simpa [waveSum] using (start b).1
  exact mul_nonneg (by positivity) (add_nonneg (hp _) (hp _))

end Melting.Upper.Restrict

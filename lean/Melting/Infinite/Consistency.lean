import Melting.Infinite.Relabel
import Melting.Infinite.Exchange

noncomputable section
open Orientation MeasureTheory Real
namespace Melting.Infinite
open Orientation.Infinite (edge_sub face_sub outer_B)

variable {Λ Δ : Region} {w E β M : ℝ} {F : Config → ℝ}

private lemma sum_swap {ι : Type} [DecidableEq ι] {D S : Finset ι}
    (h : D ⊆ S) (g k : ι → ℝ) (he : ∀ i, i ∉ D → g i = k i) :
    ∑ i ∈ S, g i + ∑ i ∈ D, k i = ∑ i ∈ S, k i + ∑ i ∈ D, g i := by
  have hh : ∑ i ∈ S \ D, g i = ∑ i ∈ S \ D, k i :=
    Finset.sum_congr rfl fun i hi => he i (Finset.mem_sdiff.mp hi).2
  rw [← Finset.sum_sdiff h,← Finset.sum_sdiff h,hh]
  ac_rfl

lemma outer_curl {A : Type} [AddCommGroup A] (g k : Edge → A)
    (he : ∀ e, e ∉ edges Λ → g e = k e) (f : Face) (hf : f ∉ faces Λ) :
    curl g f = curl k f := by
  have h := inactive_curl (g-k) (Λ := Λ) (fun e he' => sub_eq_zero.mpr (he e he')) f hf
  apply sub_eq_zero.mp
  rw [← h]
  simp only [curl,Pi.sub_apply]
  split <;> abel

lemma balance (h : Λ ⊆ Δ) (w E β : ℝ) (z : Config) (t : Draw Λ) :
    weight Δ w E β (draw Λ z t) * weight Λ w E β z =
      weight Δ w E β z * weight Λ w E β (draw Λ z t) := by
  let y := draw Λ z t
  let s := fun z : Config => fun e => (z.2 e : ℝ)
  let L := fun z : Config => localQ (B z.1) (s z)
  have he (e) (he : e ∉ edges Λ) : B y.1 e = B z.1 e :=
    outer_B z.1 (t.1.1,t.2) he
  have hs (e) (he : e ∉ edges Λ) : s y e = s z e := by simp [s,y,outside_s _ _ _ he]
  have hl (f) (hf : f ∉ faces Λ) : L y f = L z f := by
    simp only [L,localQ_center]
    exact congrArg Neg.neg (outer_curl _ _ (fun e h' => by rw [he e h',hs e h']) _ hf)
  have hp := sum_swap (edge_sub h) (fun e => P (B y.1) e ^ 2) (fun e => P (B z.1) e ^ 2)
    (fun i hi => by rw [P,he i hi]; rfl)
  have hq := sum_swap (face_sub h) (fun f => Orientation.sq (L y f)) (fun f => Orientation.sq (L z f))
    (fun i hi => by rw [hl i hi])
  have hc := sum_swap (face_sub h) (fun f => curl (s y) f ^ 2) (fun f => curl (s z) f ^ 2)
    (fun i hi => by rw [outer_curl _ _ hs i hi])
  have eq : energy Δ w E y + energy Λ w E z = energy Δ w E z + energy Λ w E y := by
    unfold energy action
    unfold L s at *
    linarith only [hp,congrArg (w * ·) hq,congrArg (E * ·) hc]
  unfold weight
  rw [← exp_add,← exp_add,← mul_add,← mul_add,eq]

def pairWeight (w E β : ℝ) (z : Pair Δ Λ) :=
  weight Δ w E β (X z) * weight Λ w E β (Y z) / massAt Λ w E β (X z)

lemma pair_exchange (h : Λ ⊆ Δ) (hΛ : IsBox Λ) (hΔ : IsBox Δ) (w E β : ℝ) (z : Pair Δ Λ) :
    pairWeight w E β (swapD hΔ z) = pairWeight w E β z := by
  have hm : massAt Λ w E β (Y z) = massAt Λ w E β (X z) := by
    simp only [massAt,ρ,Y,draw_draw]
  rw [pairWeight,pairWeight,swap_X h,swap_Y h,mass_ng hΛ,hm]
  simp only [weight,ng_energy]
  exact congrArg (· / massAt Λ w E β (X z)) (balance h w E β (X z) z.2)

lemma pair_meas (Δ Λ : Region) (w E β : ℝ) :
    Measurable (pairWeight (Δ := Δ) (Λ := Λ) w E β) := by
  have hm : Measurable (X (Δ := Δ) (Λ := Λ)) := (cont_put Δ).measurable.comp measurable_fst
  exact (((measurable_ρ Δ w E β 0).comp measurable_fst).mul
    ((cont_ρ Λ w E β).measurable.comp (hm.prodMk measurable_snd))).div
      ((meas_mass Λ w E β).comp hm)

lemma pair_int (hΛ : IsBox Λ) (hΔ : IsBox Δ) (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) :
    Integrable (pairWeight w E β) ((ref Δ).prod (ref Λ)) ∧
      ∀ p : Draw Δ, (∫ r, pairWeight w E β (p,r) ∂ref Λ) = ρ Δ w E β 0 p := by
  have eq (p : Draw Δ) (r : Draw Λ) : pairWeight w E β (p,r) =
      ρ Δ w E β 0 p * ρ Λ w E β (put Δ p) r / massAt Λ w E β (put Δ p) := rfl
  have hi (p : Draw Δ) : (∫ r, pairWeight w E β (p,r) ∂ref Λ) = ρ Δ w E β 0 p := by
    simp only [eq,integral_div,integral_const_mul]
    exact mul_div_cancel_right₀ _ (mass_pos hΛ hw hE hb (put Δ p)).ne'
  refine ⟨(integrable_prod_iff (pair_meas Δ Λ w E β).aestronglyMeasurable).mpr ⟨?_,?_⟩,hi⟩
  · filter_upwards with p
    simp only [eq]
    exact ((int_ρ hΛ hw hE hb _).const_mul _).div_const _
  · have hn (z : Pair Δ Λ) : ‖pairWeight w E β z‖ = pairWeight w E β z :=
      Real.norm_of_nonneg (div_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le)
        (mass_pos hΛ hw hE hb _).le)
    simp only [hn,hi]
    exact integrable_ρ hΔ hw hE hb

theorem consistent (h : Λ ⊆ Δ) (hΛ : IsBox Λ) (hΔ : IsBox Δ)
    (hw : 0 < w) (hE : 0 < E) (hb : 0 < β)
    (hf : Measurable F) (hM : ∀ z, |F z| ≤ M) (hF : Stable F) :
    expect Δ w E β (fun z => K Λ w E β z F) = expect Δ w E β F := by
  let ν := (ref Δ).prod (ref Λ)
  let G := fun z : Pair Δ Λ => pairWeight w E β z * F (X z)
  have hm : Measurable G := (pair_meas Δ Λ w E β).mul
    (hf.comp ((cont_put Δ).measurable.comp measurable_fst))
  obtain ⟨hi,hi'⟩ := pair_int hΛ hΔ hw hE hb
  have hg : Integrable G ν := by
    refine (hi.norm.mul_const M).mono' hm.aestronglyMeasurable ?_
    filter_upwards with z
    unfold G
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  have he := swap_ref h hΔ
  have hh : (∫ z, G (swapD hΔ z) ∂ν) = (∫ z, G z ∂ν) := by
    rw [← integral_map he.measurable.aemeasurable hm.aestronglyMeasurable,he.map_eq]
  change (∫ z, (G ∘ swapD hΔ) z ∂(ref Δ).prod (ref Λ)) = (∫ z, G z ∂(ref Δ).prod (ref Λ)) at hh
  rw [integral_prod _ (he.integrable_comp_of_integrable hg),integral_prod G hg] at hh
  unfold expect
  congr 1
  refine Eq.trans ?_ (hh.trans ?_)
  · apply integral_congr_ae
    filter_upwards with p
    simp only [Function.comp_apply,G,pair_exchange h hΛ hΔ,swap_X h hΔ,hF _ _]
    simp only [pairWeight,X,Y,K,ρ,show ∀ t, put Δ t = draw Δ 0 t from fun _ => rfl,
      div_mul_eq_mul_div,mul_assoc,integral_div,integral_const_mul]
    rw [mul_div_assoc]
  · apply integral_congr_ae
    filter_upwards with p
    simp only [G,X,integral_mul_const,hi']
    rfl

end Melting.Infinite

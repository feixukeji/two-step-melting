import Melting.Fine.Product
import Melting.Upper.Embedding

/-! Embedding translated boxes with disjoint sets of active rows. -/
noncomputable section
open Orientation MeasureTheory Real Finset
open Melting.Upper Melting.Upper.Block
namespace Melting.Fine

variable {I : Type} {s : Finset I}

structure Packing (Λ Δ : Region) (s : Finset I) (t : I → T) : Prop where
  insideE : ∀ i ∈ s, ∀ e ∈ edges Δ, front (t i) e ∈ edges Λ
  insideF : ∀ i ∈ s, ∀ f ∈ faces Δ, (f.1+t i,f.2) ∈ faces Λ
  sepE : ∀ i ∈ s, ∀ j ∈ s, ∀ e, back (t i) e ∈ edges Δ → back (t j) e ∈ edges Δ → i = j
  sepF : ∀ i ∈ s, ∀ j ∈ s, ∀ f, backF (t i) f ∈ faces Δ → backF (t j) f ∈ faces Δ → i = j

private lemma tiled_sum {E M : Type} [AddCommMonoid M]
    (S D : Finset E) (b f : I → E → E) (hbf : ∀ i e, b i (f i e) = e)
    (hfb : ∀ i e, f i (b i e) = e) (hin : ∀ i ∈ s, ∀ e ∈ D, f i e ∈ S)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, ∀ e, b i e ∈ D → b j e ∈ D → i = j)
    (X : I → E → V) (hx : ∀ i e, e ∉ D → X i e = 0)
    (g : E → V → M) (hg : ∀ e, g e 0 = 0) :
    ∑ e ∈ S, g e (∑ i ∈ s, X i (b i e)) =
      ∑ i ∈ s, ∑ e ∈ D, g (f i e) (X i e) := by
  classical
  have he (e) : g e (∑ i ∈ s, X i (b i e)) = ∑ i ∈ s, g e (X i (b i e)) := by
    by_cases h : ∃ i ∈ s, b i e ∈ D
    · obtain ⟨i,hi,he⟩ := h
      have hz (j) (hj : j ∈ s) (hne : j ≠ i) : X j (b j e) = 0 :=
        hx j _ fun h => hne (hsep _ hj _ hi _ h he)
      rw [sum_eq_single_of_mem i hi hz,sum_eq_single_of_mem i hi
        (fun j hj hn => by rw [hz j hj hn,hg])]
    · push Not at h
      rw [sum_eq_zero (fun i hi => hx i _ (h i hi)),hg,
        sum_eq_zero (fun i hi => by rw [hx i _ (h i hi),hg])]
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have hs : D.image (f i) ⊆ S := image_subset_iff.mpr (hin i hi)
  rw [← sum_subset hs (f := fun e => g e (X i (b i e))) (by
    intro e _ hn
    rw [hx i _ (fun h => hn (mem_image.mpr ⟨b i e,h,hfb i e⟩)),hg]),
    sum_image (Function.LeftInverse.injective (hbf i)).injOn]
  simp_rw [hbf]

variable {Λ Δ : Region} {t : I → T} {w β : ℝ}

def assembleB (s : Finset I) (t : I → T) (p : I → Sample Δ) :=
  ∑ i ∈ s, move (t i) (sampleB (p i))

lemma assemble_curl (p : I → Sample Δ) (f : Face) :
    curl (assembleB s t p) f = ∑ i ∈ s, curl (sampleB (p i)) (backF (t i) f) := by
  simp_rw [← move_curl]
  unfold assembleB curl
  split <;> simp [Finset.sum_apply,sum_sub_distrib,sum_add_distrib]

lemma realize_packing (hΛ : IsBox Λ) (h : Packing Λ Δ s t) (p : I → Sample Δ) :
    ∃ z : Sample Λ, sampleB z = assembleB s t p := by
  apply realize_box hΛ
  · intro e he
    rw [assembleB,Finset.sum_apply]
    apply sum_eq_zero
    intro i hi
    exact inactive_B (p i) _ fun hm => he (by simpa using h.insideE i hi _ hm)
  · intro f
    rw [assemble_curl]
    refine ⟨∑ i ∈ s, totalCharge (p i) (backF (t i) f),?_⟩
    rw [show lat = ⇑latHom from rfl,map_sum]
    exact sum_congr rfl fun _ _ => (totalCharge_eq _ _).symm

lemma assemble_sub (p q : I → Sample Δ) :
    assembleB s t (p-q) = assembleB s t p - assembleB s t q := by
  funext e
  simp [assembleB,Block.move,Finset.sum_apply,sampleB_sub,sum_sub_distrib]

lemma Packing.face_sum (h : Packing Λ Δ s t) {M : Type} [AddCommMonoid M]
    (p : I → Sample Δ) (g : Face → V → M) (hg : ∀ f, g f 0 = 0) :
    ∑ f ∈ faces Λ, g f (curl (assembleB s t p) f) =
      ∑ i ∈ s, ∑ f ∈ faces Δ, g (f.1+t i,f.2) (curl (sampleB (p i)) f) := by
  simp_rw [assemble_curl]
  exact tiled_sum _ _ (fun i => backF (t i)) (fun i f => (f.1+t i,f.2))
    (by simp [backF]) (by simp [backF]) h.insideF h.sepF (fun i => curl (sampleB (p i)))
    (fun i => inactive_curl _ (inactive_B (p i))) g hg

lemma Packing.density (h : Packing Λ Δ s t) (hw : 0 < w) (hb : 0 < β)
    (p : I → Sample Δ) (z : Sample Λ) (hz : sampleB z = assembleB s t p) :
    law Λ w β z = ∏ i ∈ s, law Δ w β (p i) := by
  have hp : ∑ e ∈ edges Λ, P (assembleB s t p) e ^ 2 =
      ∑ i ∈ s, ∑ e ∈ edges Δ, P (sampleB (p i)) e ^ 2 := by
    have he (i : I) (e : Edge) : dir (front (t i) e) = dir e := by
      simpa using (back_dir (t i) (front (t i) e)).symm
    simpa only [P,assembleB,Finset.sum_apply,Block.move,he] using tiled_sum _ _
      (fun i => back (t i)) (fun i => front (t i)) (fun i => back_front _)
      (fun i => front_back _) h.insideE h.sepE (fun i => sampleB (p i))
      (fun i => inactive_B (p i)) (fun e x => dot (dir e) x ^ 2) (by simp [dot])
  have hc := h.face_sum p (fun _ x => Orientation.sq x) (fun _ => sq_zero)
  simp only [law,density_zero hw hb,elastic_norm _ hw hb,hz,hp,hc,← exp_sum,
    sum_neg_distrib,sum_add_distrib,← mul_sum]

lemma Packing.amp (h : Packing Λ Δ s t) (p : I → Sample Δ)
    (z : Sample Λ) (hz : sampleB z = assembleB s t p) (k : V) (ξ : Pol) :
    Fine.amp Λ k ξ z = ∑ i ∈ s, phase (dot k (lat (t i))) * Fine.amp Δ k ξ (p i) := by
  have he (j : Axis) :
      qHat Λ k (state Λ z) j =
        ∑ i ∈ s, phase (dot k (lat (t i))) * qHat Δ k (state Δ (p i)) j := by
    let g := fun f x => phase (dot k (center f)) * (coord (-x) j : ℂ)
    have hg (i : I) (f : Face) (x : V) :
        g (f.1+t i,f.2) x = phase (dot k (lat (t i))) * g f x := by
      have h₁ : dot k (center (f.1+t i,f.2)) = dot k (lat (t i)) + dot k (center f) := by
        simp [center,dot]; ring
      unfold g
      rw [h₁,Orientation.Infinite.phase_add,mul_assoc]
    have hh := h.face_sum p g (by simp [g,coord])
    simp_rw [← hz,hg,← mul_sum] at hh
    simpa only [g,sampleB,curl_B,neg_neg,qHat,state] using hh
  unfold Fine.amp Orientation.amplitude
  simp_rw [he,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem packing_bound (hΛ : IsBox Λ) (h : Packing Λ Δ s t) (hw : 0 < w) (hb : 0 < β)
    (k : V) (ξ : Pol) : s.card * power w β k ξ Δ ≤ power w β k ξ Λ := by
  classical
  apply copies_bound (u := fun i => phase (dot k (lat (t i)))) hw hb (fun i => phase_norm _)
  intro J _ x
  choose z hz using fun i => realize_packing hΛ h (x i)
  have hd (i j) : sampleB (z i-z j) = assembleB s t (x i-x j) := by
    rw [sampleB_sub,hz,hz,assemble_sub]
  have hh := wave_kernel hw hb k ξ z
  change 0 ≤ ∑ i, ∑ j, law Λ w β (z i-z j) *
    (power w β k ξ Λ - ‖amp Λ k ξ (z i-z j)‖^2) at hh
  simp_rw [h.density hw hb _ _ (hd _ _),h.amp _ _ (hd _ _)] at hh
  exact hh

end Melting.Fine

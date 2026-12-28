import Melting.Fine.Scalar.Rotation

/-! Rotated packings preserve both the centered law and the wave test.
Only realizability is needed, so no Jacobian for the displacement cell
is involved. -/
noncomputable section
open Orientation Real Finset Melting.Upper Melting.Upper.Block
namespace Melting.Fine.Scalar

variable {w β : ℝ} {Λ Γ Δ : Region} {I : Type} {s : Finset I} {t : I → T}

lemma edges_subset (h : Δ ⊆ Γ) : edges Δ ⊆ edges Γ := by
  intro e he
  obtain ⟨x,hx,he⟩ := mem_biUnion.mp he
  exact mem_biUnion.mpr ⟨x,h hx,he⟩

lemma faces_subset (h : Δ ⊆ Γ) : faces Δ ⊆ faces Γ := by
  intro f hf
  obtain ⟨x,hx,hf⟩ := mem_biUnion.mp hf
  exact mem_biUnion.mpr ⟨x,h hx,hf⟩

lemma enlarge (h : Packing Λ Δ s t) (hs : Λ ⊆ Γ) : Packing Γ Δ s t :=
  ⟨fun i hi e he => edges_subset hs (h.insideE i hi e he),
    fun i hi f hf => faces_subset hs (h.insideF i hi f hf),h.sepE,h.sepF⟩

lemma away (h : Packing Λ Δ s t) (p : I → Sample Δ) (e : Edge) (he : e ∉ edges Λ) :
    assembleB s t p e = 0 := by
  rw [assembleB,Finset.sum_apply]
  exact sum_eq_zero fun i hi => inactive_B (p i) _ fun hn =>
    he (by simpa using h.insideE i hi _ hn)

lemma realize_turn (hΛ : IsBox Λ) (h : Packing (Λ.image turn.symm) Δ s t)
    (p : I → Sample Δ) : ∃ z : Sample Λ, sampleB z = rotated (assembleB s t p) := by
  apply realize_box hΛ
  · intro e
    obtain ⟨i,rfl⟩ := turnE.surjective e
    rw [mem_E,rotated_edge]
    intro hn
    simp [away h p _ hn]
  · intro f
    obtain ⟨g,rfl⟩ := turnF.surjective f
    refine ⟨turn (∑ i ∈ s, totalCharge (p i) (backF (t i) g)),?_⟩
    rw [← R_lat,rotated_curl,assemble_curl,show lat = ⇑latHom from rfl,map_sum latHom]
    exact congrArg R (sum_congr rfl fun _ _ => (totalCharge_eq _ _).symm)

variable {z : Sample Λ} {p : Sample Γ}

lemma law_turn (hw : 0 < w) (hb : 0 < β) (hs : Λ.image turn.symm ⊆ Γ)
    (hp : ∀ e ∉ edges (Λ.image turn.symm), sampleB p e = 0)
    (hz : sampleB z = rotated (sampleB p)) : law Λ w β z = law Γ w β p := by
  have he : ∑ e ∈ edges Γ, P (sampleB p) e ^ 2 = ∑ e ∈ edges Λ, P (sampleB z) e ^ 2 := by
    rw [← sum_subset (edges_subset hs) (fun e _ hn => by simp [P,dot,hp e hn])]
    exact sum_equiv turnE (fun e => (mem_E Λ e).symm) fun e _ => by rw [hz,rotated_P]
  have hf : ∑ f ∈ faces Γ, Orientation.sq (curl (sampleB p) f) =
      ∑ f ∈ faces Λ, Orientation.sq (curl (sampleB z) f) := by
    rw [← sum_subset (faces_subset hs) (fun f _ hn => by
      rw [inactive_curl _ hp f hn,sq_zero])]
    apply sum_equiv turnF (fun f => (mem_F Λ f).symm)
    intro f _
    rw [hz,rotated_curl,Orientation.sq,Orientation.sq,R_dot]
  rw [law,law,density_zero hw hb,density_zero hw hb,elastic_norm _ hw hb,elastic_norm _ hw hb,
    he,hf]

lemma amp_eq (k e : V) (z : Sample Λ) :
    amp Λ k (realPol e) z =
      ∑ f ∈ faces Λ, phase (dot k (center f)) * (dot e (-curl (sampleB z) f) : ℝ) := by
  simp only [amp,Orientation.amplitude,qHat,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  simp [Fin.sum_univ_two,realPol,coord,sampleB,state,curl_B,dot]
  ring

lemma amp_turn (hs : Λ.image turn.symm ⊆ Γ)
    (hp : ∀ e ∉ edges (Λ.image turn.symm), sampleB p e = 0)
    (hz : sampleB z = rotated (sampleB p)) (k e : V) :
    amp Λ (R k) (realPol (R e)) z = amp Γ k (realPol e) p := by
  rw [amp_eq,amp_eq]
  symm
  rw [← sum_subset (faces_subset hs) (fun f _ hn => by simp [inactive_curl _ hp f hn,dot])]
  apply sum_equiv turnF (fun f => (mem_F Λ f).symm)
  intro f _
  rw [R_center,R_dot,hz,rotated_curl,← map_neg,R_dot]

theorem rotated_packing (hΛ : IsBox Λ) (hΓ : IsBox Γ) (hs : Λ.image turn.symm ⊆ Γ)
    (h : Packing (Λ.image turn.symm) Δ s t) (hw : 0 < w) (hb : 0 < β) (k e : V) :
    s.card * power w β k (realPol e) Δ ≤ power w β (R k) (realPol (R e)) Λ := by
  classical
  apply copies_bound (u := fun i => phase (dot k (lat (t i)))) hw hb (fun i => phase_norm _)
  intro J _ x
  have h' := enlarge h hs
  choose z hz using fun i => realize_turn hΛ h (x i)
  choose p hp using fun i => realize_packing hΓ h' (x i)
  have he (i j) : sampleB (p i-p j) = assembleB s t (x i-x j) := by
    rw [sampleB_sub,hp,hp,assemble_sub]
  have hr (i j) : sampleB (z i-z j) = rotated (sampleB (p i-p j)) := by
    rw [sampleB_sub,hz,hz,he,assemble_sub,rotated_sub]
  have ha (i j) : ∀ a ∉ edges (Λ.image turn.symm), sampleB (p i-p j) a = 0 := by
    rw [he]; exact away h _
  have hh := wave_kernel hw hb (R k) (realPol (R e)) z
  change 0 ≤ ∑ i, ∑ j, law Λ w β (z i-z j) *
    (power w β (R k) (realPol (R e)) Λ - ‖amp Λ (R k) (realPol (R e)) (z i-z j)‖^2) at hh
  simp_rw [fun i j => law_turn hw hb hs (ha i j) (hr i j),
    fun i j => amp_turn hs (ha i j) (hr i j),h'.density hw hb _ _ (he _ _),
    h'.amp _ _ (he _ _)] at hh
  exact hh

end Melting.Fine.Scalar

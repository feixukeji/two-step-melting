import Melting.Infinite.Basic

noncomputable section
open MeasureTheory
open Orientation hiding move
namespace Melting.Infinite
open Orientation.Infinite (move head_move tail_move cont_shift shift_P Translates trans_edges
  trans_faces indexEquiv siteEquiv copy_fill count_equiv)

lemma cont_translate (r : T) : Continuous (translate r) :=
  ((cont_shift r).comp continuous_fst).prodMk
    (continuous_pi fun e => (continuous_apply (move r e)).comp continuous_snd)

lemma tr_B (r : T) (z : Config) (e : Edge) :
    B (translate r z).1 e = B z.1 (move r e) := by
  simp only [translate,B,d,u,shift,head_move,tail_move]; rfl

lemma tr_dir (r : T) (e : Edge) : dir (move r e) = dir e := by
  rw [dir,head_move,tail_move,add_sub_add_right_eq_sub]; rfl

lemma tr_Ω (r : T) (z : Config) (x : T) : Ω (translate r z) x = Ω z (x+r) := by
  have hx (e) : move r e ∈ starEdges (x+r) ↔ e ∈ starEdges x := by
    rw [star_end,star_end,head_move,tail_move,add_left_inj,add_left_inj]
  let L := fun e => endpoint (B z.1) (fun e => z.2 e) e (x+r)
  have he (e) : endpoint (B (translate r z).1) (fun e => (translate r z).2 e) e x =
      L (move r e) := by
    simp only [L,endpoint,tr_B,tr_dir,head_move,add_left_inj]; rfl
  unfold Ω angle
  rw [Finset.sum_congr rfl (fun i _ => he i),← Finset.sum_attach,
    ← Finset.sum_attach (starEdges (x+r))]
  exact congrArg (· / (6:ℝ)) ((indexEquiv hx).sum_comp (fun i => L i))

lemma tr_ng (r : T) (z : Config) (n : T → ℤ) :
    translate r (gaugeN n z) = gaugeN (fun x => n (x+r)) (translate r z) := by
  refine Prod.ext (Prod.ext rfl ?_) ?_ <;> funext e <;>
    simp only [translate,gaugeN,shift,show (e.1+r,e.2) = move r e from rfl,
      tail_move,head_move,add_sub_add_right_eq_sub]

lemma tr_can (r : T) (z : Config) :
    translate r (canonical z) = canonical (translate r z) := by
  simp only [canonical,tr_ng,tr_Ω]

lemma tr_Q (r : T) (z : Config) (f : Face) :
    localQ (B (translate r z).1) (fun e => (translate r z).2 e) f =
      localQ (B z.1) (fun e => z.2 e) (move r f) := by
  obtain ⟨x,i⟩ := f
  cases i <;> simp only [show move r (x,false) = (x+r,false) from rfl,
    show move r (x,true) = (x+r,true) from rfl,localQ_up,localQ_down,tr_B] <;>
    simp [move,translate,add_right_comm _ r]

variable {Λ Δ : Region} {r : T}

lemma trans_free (h : Translates Λ Δ r) (e : Edge) :
    move r e ∈ free Δ ↔ e ∈ free Λ := by
  simp only [free,Finset.mem_filter,trans_edges h]
  simp only [move,h _]

def copyDraw (h : Translates Λ Δ r) : Draw Λ ≃ᵐ Draw Δ :=
  ((MeasurableEquiv.arrowCongr' (indexEquiv (trans_edges h)) (MeasurableEquiv.refl T)).prodCongr
   (MeasurableEquiv.arrowCongr' (indexEquiv (trans_free h)) (MeasurableEquiv.refl ℤ))).prodCongr
   (MeasurableEquiv.arrowCongr' (siteEquiv h) (MeasurableEquiv.refl V))

lemma copy_draw (h : Translates Λ Δ r) (t : Draw Λ) :
    translate r (draw Δ 0 (copyDraw h t)) = draw Λ 0 t := by
  refine Prod.ext (copy_fill h (t.1.1,t.2)) ?_
  funext e
  change (draw Δ 0 (copyDraw h t)).2 (move r e) = _
  have he (i : ↥(free Λ)) :
      (copyDraw h t).1.2 (indexEquiv (trans_free h) i) = t.1.2 i := by
    change t.1.2 ((indexEquiv (trans_free h)).symm _) = _
    rw [Equiv.symm_apply_apply]
  by_cases hf : e ∈ free Λ
  · simp only [draw,hf,(trans_free h e).mpr hf,↓reduceDIte]
    exact he ⟨e,hf⟩
  · simp [draw,trans_free h,hf]

lemma copy_ref (h : Translates Λ Δ r) :
    MeasurePreserving (copyDraw h) (ref Λ) (ref Δ) := by
  let e := MeasurableEquiv.arrowCongr' (siteEquiv h) (MeasurableEquiv.refl V)
  have hm : MeasurePreserving e volume volume :=
    volume_preserving_arrowCongr' (siteEquiv h) (MeasurableEquiv.refl V) (MeasurePreserving.id _)
  have he : e ⁻¹' cell Δ = cell Λ := by
    ext z
    change (∀ i, z ((siteEquiv h).symm i) ∈ unitCell) ↔ _
    exact ((siteEquiv h).symm.surjective.forall (p := fun i => z i ∈ unitCell)).symm
  have ht : MeasurePreserving e (volume.restrict (cell Λ)) (volume.restrict (cell Δ)) := by
    refine ⟨e.measurable,?_⟩
    rw [← he,← Measure.restrict_map hm.measurable (cell_measurable Δ),hm.map_eq]
  exact (count_equiv ((MeasurableEquiv.arrowCongr' (indexEquiv (trans_edges h))
    (MeasurableEquiv.refl T)).prodCongr (MeasurableEquiv.arrowCongr'
    (indexEquiv (trans_free h)) (MeasurableEquiv.refl ℤ)))).prod ht

lemma weight_move (h : Translates Λ Δ r) (w E β : ℝ) (z : Config) :
    weight Λ w E β (translate r z) = weight Δ w E β z := by
  have hs {ι : Type} {D S : Finset (T × ι)}
      (he : ∀ x, move r x ∈ S ↔ x ∈ D) (f : T × ι → ℝ) :
      ∑ x ∈ D, f (move r x) = ∑ x ∈ S, f x := by
    rw [← Finset.sum_attach,← Finset.sum_attach S]
    exact (indexEquiv he).sum_comp (fun i => f i)
  have hc (f) : curl (fun e => ((translate r z).2 e : ℝ)) f =
      curl (fun e => (z.2 e : ℝ)) (move r f) := by
    simp [translate,curl,move,add_right_comm _ r]
  have hp (e) : P (B (translate r z).1) e = P (B z.1) (move r e) := shift_P r z.1 e
  simp only [weight,energy,action,hp,tr_Q,hc]
  rw [hs (trans_edges h) (fun e => P (B z.1) e ^ 2),
    hs (trans_faces h) (fun f => Orientation.sq (localQ (B z.1) (fun e => z.2 e) f)),
    hs (trans_faces h) (fun f => curl (fun e => (z.2 e : ℝ)) f ^ 2)]

theorem expect_move (h : Translates Λ Δ r) (w E β : ℝ) (F : Config → ℝ) :
    expect Δ w E β (F ∘ translate r) = expect Λ w E β F := by
  have hw (t : Draw Λ) : ρ Δ w E β 0 (copyDraw h t) = ρ Λ w E β 0 t := by
    rw [ρ,ρ,← weight_move h,copy_draw]
  unfold expect massAt
  rw [← (copy_ref h).integral_comp' (fun t => ρ Δ w E β 0 t * (F ∘ translate r) (draw Δ 0 t)),
    ← (copy_ref h).integral_comp' (ρ Δ w E β 0)]
  simp only [Function.comp_apply,hw,copy_draw]

end Melting.Infinite

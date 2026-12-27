import Orientation.Infinite.Exchange

/-! Covariance of the finite laws by reindexing both factors of the sample space. -/
noncomputable section
open MeasureTheory Filter
namespace Orientation.Infinite

lemma cont_shift (r : T) : Continuous (shift r) := by unfold shift; fun_prop

def move {ι : Type} (r : T) (e : T × ι) := (e.1+r,e.2)

lemma tail_move (r : T) (e : Edge) : tail (move r e) = tail e + r := by
  simp only [tail,move]; by_cases h : e.2 = 2 <;> simp [h,add_right_comm]
lemma head_move (r : T) (e : Edge) : head (move r e) = head e + r := by
  simp only [head,move]; by_cases h : e.2 = 0 <;> simp [h,add_right_comm]

lemma shift_P (r : T) (s : State) (e : Edge) :
    P (B (shift r s)) e = P (B s) (move r e) := by
  simp [P,dir,B,d,u,head_move,tail_move,shift,show (e.1+r,e.2) = move r e from rfl]

lemma shift_q (r : T) (s : State) (f : Face) :
    q (shift r s) f = q s (move r f) := by
  simp [q,curl,move,shift,add_right_comm _ r]

variable {Λ Δ : Region} {r : T}

def Translates (Λ Δ : Region) (r : T) := ∀ x, x+r ∈ Δ ↔ x ∈ Λ

lemma trans_box (z r : T) (n : ℕ) : Translates (box z n) (box (z+r) n) r := by
  intro x; simp [box]; omega

lemma trans_edges (h : Translates Λ Δ r) (e : Edge) :
    move r e ∈ edges Δ ↔ e ∈ edges Λ := by
  simp only [edge_mem_iff,tail_move,head_move,h _]

lemma trans_faces (h : Translates Λ Δ r) (f : Face) :
    move r f ∈ faces Δ ↔ f ∈ faces Λ := by
  obtain ⟨x,i⟩ := f
  cases i <;> simp only [move,face_up,face_down,add_right_comm _ r,h _]

def indexEquiv {ι : Type} {D E : Finset (T × ι)}
    (h : ∀ x, move r x ∈ E ↔ x ∈ D) : ↥D ≃ ↥E where
  toFun i := ⟨move r i,(h _).mpr i.property⟩
  invFun i := ⟨(i.val.1-r,i.val.2),(h _).mp (by simp [move])⟩
  left_inv i := by simp [move]
  right_inv i := by simp [move]

def siteEquiv (h : Translates Λ Δ r) : ↥Λ ≃ ↥Δ where
  toFun i := ⟨i+r,(h _).mpr i.property⟩
  invFun i := ⟨i.val-r,(h _).mp (by simp)⟩
  left_inv i := by simp
  right_inv i := by simp

def copySample (h : Translates Λ Δ r) : Sample Λ ≃ᵐ Sample Δ :=
  (MeasurableEquiv.arrowCongr' (indexEquiv (trans_edges h)) (MeasurableEquiv.refl T)).prodCongr
    (MeasurableEquiv.arrowCongr' (siteEquiv h) (MeasurableEquiv.refl V))

lemma copy_fill (h : Translates Λ Δ r) (p : Sample Λ) :
    shift r (fill Δ 0 (copySample h p)) = fill Λ 0 p := by
  have hs (i : ↥Λ) : (copySample h p).2 (siteEquiv h i) = p.2 i := by
    change p.2 ((siteEquiv h).symm _) = _
    rw [Equiv.symm_apply_apply]
  have he (e : ↥(edges Λ)) :
      (copySample h p).1 (indexEquiv (trans_edges h) e) = p.1 e := by
    change p.1 ((indexEquiv (trans_edges h)).symm _) = _
    rw [Equiv.symm_apply_apply]
  apply Prod.ext
  · funext x
    by_cases hx : x ∈ Λ
    · simp only [shift,fill,hx,(h x).mpr hx,↓reduceDIte]
      exact hs ⟨x,hx⟩
    · simp [shift,fill,hx,h x]
  · funext e
    change (fill Δ 0 (copySample h p)).2 (move r e) = _
    by_cases hx : e ∈ edges Λ
    · simp only [fill,hx,(trans_edges h e).mpr hx,↓reduceDIte]
      exact he ⟨e,hx⟩
    · simp [fill,trans_edges h,hx]

lemma count_equiv {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (e : X ≃ᵐ Y) :
    MeasurePreserving e Measure.count Measure.count := by
  refine ⟨e.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply e.measurable hs,Measure.count_apply (hs.preimage e.measurable),
    Measure.count_apply hs,← e.injective.encard_image,Set.image_preimage_eq _ e.surjective]

lemma copy_ref (h : Translates Λ Δ r) :
    MeasurePreserving (copySample h) (reference Λ) (reference Δ) := by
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
  exact (count_equiv (MeasurableEquiv.arrowCongr' (indexEquiv (trans_edges h))
    (MeasurableEquiv.refl T))).prod ht

lemma weight_move (h : Translates Λ Δ r) (w : Core) (β : ℝ) (s : State) :
    weight Λ w β 0 0 (shift r s) = weight Δ w β 0 0 s := by
  have hs {ι M : Type} [AddCommMonoid M] {D E : Finset (T × ι)}
      (he : ∀ x, move r x ∈ E ↔ x ∈ D) (f : T × ι → M) :
      ∑ x ∈ D, f (move r x) = ∑ x ∈ E, f x := by
    rw [← Finset.sum_attach,← Finset.sum_attach E]
    exact (indexEquiv he).sum_comp (fun i => f i)
  have hc : cores Λ w (shift r s) = cores Δ w s := by
    simp only [cores,shift_q]
    exact hs (trans_faces h) (fun f => w (q s f))
  have hel : elastic Λ 0 0 (shift r s) = elastic Δ 0 0 s := by
    simp only [elastic,zero_mul,add_zero,shift_P]
    rw [hs (trans_edges h) (fun e => P (B s) e ^ 2)]
  simp only [weight,hc,hel]

theorem gibbs_move (h : Translates Λ Δ r) (w : Core) (β : ℝ) (g : State → ℝ) :
    gibbs Δ w β (g ∘ shift r) = gibbs Λ w β g := by
  have hw (p : Sample Λ) : density Δ w β 0 0 0 (copySample h p) = density Λ w β 0 0 0 p := by
    rw [density,density,← weight_move h,copy_fill]
  unfold gibbs resample mass
  rw [← (copy_ref h).integral_comp' (fun p => density Δ w β 0 0 0 p * (g ∘ shift r) (fill Δ 0 p)),
    ← (copy_ref h).integral_comp' (density Δ w β 0 0 0)]
  simp only [Function.comp_apply,hw,copy_fill]

end Orientation.Infinite

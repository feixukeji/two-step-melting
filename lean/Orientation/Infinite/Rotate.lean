import Orientation.Infinite.Kernel

/-! Exterior windings contribute a fixed slip shift. The fundamental domain
then absorbs the interior windings by a simultaneous translation of the
vertex and slip variables. -/
noncomputable section
open MeasureTheory Real Filter
namespace Orientation.Infinite

variable {Λ : Region}

def reduceShift (p : Sample Λ) : SiteShift Λ :=
  fun i => (-⌊(p.2 i).1⌋,-⌊(p.2 i).2⌋)
def reduceCell (p : Sample Λ) := gauge Λ (reduceShift p) + p

lemma reduce_mem (p : Sample Λ) : reduceCell p ∈ domain Λ :=
  (gauge_iff Λ p _).mpr rfl

lemma reduce_eq (p : Sample Λ) (hp : p.2 ∈ cell Λ) : reduceCell p = p := by
  have h : 0 = reduceShift p := (gauge_iff Λ p 0).mp (by
    rw [map_zero,zero_add]; exact ⟨Set.mem_univ _,hp⟩)
  rw [reduceCell,← h,map_zero,zero_add]

lemma reduce_gauge (p : Sample Λ) (m : SiteShift Λ) :
    reduceCell (gauge Λ m + p) = reduceCell p := by
  have h := reduce_mem (gauge Λ m + p)
  unfold reduceCell at h ⊢
  rw [← add_assoc,← map_add] at h ⊢
  rw [show reduceShift (gauge Λ m+p) + m = reduceShift p from (gauge_iff Λ p _).mp h]

def outside (Λ : Region) (t : ℝ) (s : State) (x : T) := if x ∈ Λ then (0:T) else winding t s x

def turn (Λ : Region) (t : ℝ) (s : State) : Sample Λ :=
  (fun e => outside Λ t s (tail e) - outside Λ t s (head e),
   fun i => latticeCoords (t • J (lat i)))

lemma wind_fill (t : ℝ) (s : State) (p : Sample Λ) (x : T) :
    winding t (fill Λ s p) x = outside Λ t s x -
      zeroExtend (reduceShift (turn Λ t s + p)) x := by
  by_cases h : x ∈ Λ
  · simp [outside,winding,zeroExtend,h,fill,reduceShift,turn,add_comm]
  · simp [outside,winding,zeroExtend,h,fill]

lemma turn_fill (t : ℝ) (s : State) (p : Sample Λ) :
    fill Λ (rotate t s) (reduceCell (turn Λ t s + p)) = rotate t (fill Λ s p) := by
  apply Prod.ext
  · funext x
    by_cases h : x ∈ Λ
    · simp only [rotate,wind_fill]
      simp only [reduceCell,fill,h,↓reduceDIte,Prod.snd_add,Pi.add_apply]
      simp [gauge,turn,outside,zeroExtend,h,reduceShift]
      all_goals ext <;> simp <;> ring
    · simp [rotate,fill,h,winding]
  · funext e
    by_cases h : e ∈ edges Λ
    · simp only [rotate,wind_fill]
      simp only [reduceCell,fill,h,↓reduceDIte,Prod.fst_add,Pi.add_apply]
      simp only [gauge,turn,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
      abel
    · have hh := h
      rw [edge_mem_iff,not_or] at hh
      simp [rotate,fill,h,winding,hh]

lemma turn_integral (Λ : Region) (w : Core) (β t : ℝ) (s : State) (g : State → ℝ) :
    (∫ p, density Λ w β 0 0 (rotate t s) p * g (fill Λ (rotate t s) p) ∂reference Λ) =
    ∫ p, density Λ w β 0 0 s p * g (rotate t (fill Λ s p)) ∂reference Λ := by
  let f := fun p : Sample Λ => weight Λ w β 0 0 (fill Λ (rotate t s) (reduceCell p)) *
      g (fill Λ (rotate t s) (reduceCell p))
  calc
    _ = ∫ p, f p ∂reference Λ := by
      apply integral_congr_ae
      filter_upwards [ae_cell Λ] with p hp
      unfold f
      rw [reduce_eq p hp]; rfl
    _ = ∫ p, f (turn Λ t s + p) ∂reference Λ :=
      (shift_integral f (by intros; simp [f,reduce_gauge]) _).symm
    _ = _ := by simp only [f,turn_fill,weight_rotate,density]

theorem kernel_rotate (Λ : Region) (w : Core) (β t : ℝ) (s : State) (g : State → ℝ) :
    resample Λ w β (rotate t s) g = resample Λ w β s (g ∘ rotate t) := by
  unfold resample mass
  rw [turn_integral]
  have h := turn_integral Λ w β t s (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  rfl

lemma allowed_meas (w : Core) : MeasurableSet {s | allowed w s} := by
  simp only [allowed,Set.ofPred_and,Set.ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun x => ?_) (MeasurableSet.iInter fun f => ?_)
  · exact ((measurable_pi_apply x).comp measurable_fst)
      (measurableSet_Ico.prod measurableSet_Ico)
  · exact (cont_q f).measurable (t := {z | w z ≠ ⊤}) (Set.to_countable _).measurableSet

theorem dlr_rotate {w₀ β : ℝ} {w : Core} {μ : Measure State}
    (hw : admissibleCore w₀ w) (hb : 0 < β) (H : DLR μ w β) (t : ℝ) :
    DLR (μ.map (rotate t)) w β := by
  have := H.1
  have hm := measurable_rotate t
  have ha : ∀ᵐ s ∂μ.map (rotate t), allowed w s :=
    (ae_map_iff hm.aemeasurable (allowed_meas w)).mpr (H.2.1.mono fun _ h => allowed_rotate h t)
  refine ⟨inferInstance,ha,fun D hD => ⟨ha.mono (fun _ h => local_normalized D _ hw hb h),?_⟩⟩
  rintro g hg ⟨R,hR⟩
  refine ⟨int_kernel D hw hb hg hR _,?_⟩
  rw [integral_map hm.aemeasurable (meas_kernel D w β hg).aestronglyMeasurable,
    integral_map hm.aemeasurable hg.aestronglyMeasurable]
  simp only [kernel_rotate]
  exact ((H.2.2 D hD).2 _ (hg.comp hm) ⟨R,fun s => hR _⟩).2

end Orientation.Infinite

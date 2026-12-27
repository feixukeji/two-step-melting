import Melting.Upper.PruneHolo
import Melting.Upper.ShiftSize

/-! The activity at complex values of the independent bonds, including
the local invariance under addition of a real site gradient. -/
noncomputable section
open Orientation Finset Real Melting.Tree
open scoped Classical
namespace Melting.Upper.Twist

abbrev Bonds (m : ℕ) := EdgeSet m → CV
abbrev Obj (m : ℕ) := Part (hex m)
variable {m n : ℕ} {κ K C t : ℝ} (hk : 1 ≤ κ) (hu : κ ≤ K)

def activityAt (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (t : ℝ) (X : Bonds m) (i : Obj m) :=
  labelIntegral (hex m) hk hu n t (extend (edges (hex m)) X) i.val

def realAt (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (t : ℝ) (X : Field m) (i : Obj m) :=
  labelWeight (hex m) hk hu n t (extend (edges (hex m)) X) i.val

def Thin (X : Bonds m) := ∀ e, ‖imaginary (X e)‖ ≤ 1

lemma sparse (m : ℕ) : Prune.Sparse (polymers (hex m)) := ⟨small,site_nonempty⟩

lemma zero_invalid {i : Obj m} (h : ¬validLabels (hex m) i.val) (X : Bonds m) :
    activityAt hk hu n t X i = 0 := by simp [activityAt,labelIntegral,labelValue,h]

lemma activity_eq {i : Obj m} (h : validLabels (hex m) i.val) (X : Bonds m) :
    activityAt hk hu n t X i =
    (triangular (subset_disjSum.mp (part_mem i).1).1 i.val.toRight).uninserted
      hk hu n t (fun e => extend (edges (hex m)) X e) (fun j => extend (edges (hex m)) X j) := by
  unfold activityAt labelIntegral Patch.uninserted
  simp_rw [label_eq hk hu _ _ _ _ (part_mem i).1 h]

lemma activity_real (n : ℕ) (t : ℝ) (X : Field m) :
    activityAt hk hu n t (liftArray X) = Prune.complexify (realAt hk hu n t X) := by
  have he : extend (edges (hex m)) (liftArray X) = liftArray (extend (edges (hex m)) X) := by
    funext e
    by_cases h : e ∈ edges (hex m) <;> simp [extend,liftArray,h]
  funext i
  rw [activityAt,he]
  exact (label_real hk hu _ _ _ _).symm

lemma extend_thin {X : Bonds m} (h : Thin X) (i : Edge) :
    ‖imaginary (extend (edges (hex m)) X i)‖ ≤ 1 := by
  unfold extend
  split
  · exact h _
  · simp [imaginary]

lemma extend_le (X : Bonds m) (e : Edge) : ‖extend (edges (hex m)) X e‖ ≤ ‖X‖ := by
  unfold extend
  split
  · exact norm_le_pi_norm _ _
  · simp

lemma valid_activity (H : Parameters K t C n) {X : Bonds m} (hx : Thin X) :
    Prune.valid (polymers (hex m)) (activityAt hk hu n t X) := by
  intro i
  by_cases h : validLabels (hex m) i.val
  · rw [activity_eq hk hu h]
    let P := triangular (subset_disjSum.mp (part_mem i).1).1 i.val.toRight
    have he := P.uninserted_bound hk hu H
      (X := fun e => extend (edges (hex m)) X e) (Y := fun j => extend (edges (hex m)) X j)
      (fun _ => extend_thin hx _) (fun _ => extend_thin hx _)
    simp only [Fintype.card_coe] at he
    exact he
  rw [zero_invalid hk hu h,norm_zero]
  exact (polymers _).nonneg _

lemma valid_real (H : Parameters K t C n) (X : Field m) :
    ∀ i, |realAt hk hu n t X i| ≤ (polymers (hex m)).bound i := by
  have h := valid_activity hk hu H (X := liftArray X) (fun e => by simp [liftArray])
  rw [activity_real] at h
  intro i
  simpa only [Prune.complexify,Complex.norm_real,Real.norm_eq_abs] using h i

lemma activity_holo (H : Parameters K t C n) {s : Set ℂ} (hs : IsOpen s)
    {X : ℂ → Bonds m} (hd : DifferentiableOn ℂ X s) (hx : ∀ z ∈ s, Thin (X z))
    {R : ℝ} (hr : ∀ z ∈ s, ‖X z‖ ≤ R) (i : Obj m) :
    DifferentiableOn ℂ (fun z => activityAt hk hu n t (X z) i) s := by
  by_cases h : validLabels (hex m) i.val
  · simp_rw [activity_eq hk hu h]
    have h' (e : Edge) : DifferentiableOn ℂ (fun z => extend (edges (hex m)) (X z) e) s := by
      by_cases he : e ∈ edges (hex m)
      · simp only [extend,he,↓reduceDIte]
        exact differentiableOn_pi.mp hd _
      · simp only [extend,he,↓reduceDIte]
        exact differentiableOn_const _
    refine Patch.uninserted_holo _ hk hu H hs _ _
      (differentiableOn_pi.mpr fun _ => h' _) (differentiableOn_pi.mpr fun _ => h' _)
      (fun z hz _ => extend_thin (hx z hz) _) (fun z hz _ => extend_thin (hx z hz) _)
      (R := R) ?_
    intro z hz
    have hp := (norm_nonneg _).trans (hr z hz)
    exact ⟨(pi_norm_le_iff_of_nonneg hp).mpr fun j => (extend_le _ j).trans (hr z hz),
      (pi_norm_le_iff_of_nonneg hp).mpr fun j => (extend_le _ j).trans (hr z hz)⟩
  · simp_rw [zero_invalid hk hu (n := n) (t := t) h]
    exact differentiableOn_const _

lemma support_active (i : Obj m) : bonds (hex m) i.val ⊆ edges (hex m) := by
  rw [bonds_eq]
  exact union_subset (cover_subset _ _) (subset_disjSum.mp (part_mem i).1).2

lemma activity_gradient (n : ℕ) (t : ℝ) (X Y : Bonds m) (i : Obj m) (v : Disp (hex m))
    (he : ∀ e : EdgeSet m, e.val ∈ bonds (hex m) i.val →
      X e = Y e + liftR (link v e)) :
    activityAt hk hu n t X i = activityAt hk hu n t Y i := by
  by_cases h : validLabels (hex m) i.val
  · rw [activity_eq hk hu h,activity_eq hk hu h]
    have hh (e : Edge) (he' : e ∈ bonds (hex m) i.val) :
        extend (edges (hex m)) X e = extend (edges (hex m)) Y e + liftR (link v e) := by
      have h₀ := support_active i he'
      simp [extend,h₀,he ⟨e,h₀⟩ he']
    let P := triangular (subset_disjSum.mp (part_mem i).1).1 i.val.toRight
    rw [← P.real_gradient hk hu (fun e => extend (edges (hex m)) Y e)
      (fun j => extend (edges (hex m)) Y j) n t v]
    congr 1
    · funext e
      exact hh e (by rw [bonds_eq]; exact mem_union_left _ e.prop)
    · funext e
      exact hh e (by rw [bonds_eq]; exact mem_union_right _ e.prop)
  · rw [zero_invalid hk hu h,zero_invalid hk hu h]

end Melting.Upper.Twist

import Orientation.Moments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Consequences of the distortion bound. No translation invariance is needed. -/
noncomputable section
open MeasureTheory Real
namespace Orientation

lemma card_six {α : Type} [DecidableEq α] (i j k l m n : α) :
    ({i,j,k,l,m,n} : Finset α).card ≤ 6 := by
  repeat' apply le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right _ 1)
  simp

lemma card_stars (x : T) : (starEdges x).card ≤ 6 ∧ (starFaces x).card ≤ 6 :=
  ⟨card_six _ _ _ _ _ _,card_six _ _ _ _ _ _⟩

lemma card_faces_le (Λ : Region) : (faces Λ).card ≤ 6 * Λ.card := by
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum (fun (x : T) (_ : x ∈ Λ) => (card_stars x).2)).trans
  simp [mul_comm]

variable {w₀ β C : ℝ} {w : Core} {Λ : Region}

lemma gibbs_scale (Λ : Region) (w : Core) (β r : ℝ) (g : State → ℝ) :
    gibbs Λ w β (fun s => r * g s) = r * gibbs Λ w β g := by
  unfold gibbs resample
  simp_rw [mul_left_comm (density Λ w β 0 0 0 _) r]
  rw [integral_const_mul,mul_div_assoc]

lemma omega_moment (hb : 0 < β) (hC : 0 ≤ C) (he : EdgeBound (gibbs Λ w β) C β)
    (x : T) : gibbs Λ w β (fun s => omega x s ^ 2) ≤ C / β / 6 := by
  let G : Edge → V := fun e => J (dir e)
  have hx := he (starEdges x) G
  have hm : ∑ e ∈ starEdges x, sq (G e) ≤ (6:ℝ) := by
    simp only [G,dir_unit,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (card_stars x).1
  have hu := hx.trans (mul_le_mul_of_nonneg_left hm (div_nonneg hC hb.le))
  have ht : (fun s => omega x s ^ 2) =
      fun s => (1/36 : ℝ) * edgeTest (starEdges x) G s ^ 2 := by
    funext s
    unfold omega edgeTest G
    ring
  rw [ht,gibbs_scale]
  linarith

lemma gibbs_cosine_lower (hw : admissibleCore w₀ w) (hb : 0 < β)
    {g : State → ℝ} (hg : Controlled Λ g) (r : ℝ) :
    1 - (r^2 / 2) * gibbs Λ w β (fun s => g s ^ 2) ≤
      gibbs Λ w β (fun s => cos (r * g s)) := by
  let ρ := density Λ w β 0 0 0
  have hm := mass_pos Λ 0 0 0 hw hb (vacuum_allowed hw)
  have h := integral_mono
    ((integrable_density Λ 0 0 0 hw hb).sub ((hg.moment hw hb 0 0 2).const_mul (r^2/2)))
    (hg.cosine hw hb r) (by
      intro p
      have hcos := Real.one_sub_sq_div_two_le_cos (x := r * g (fill Λ 0 p))
      change ρ p - r ^ 2 / 2 * (ρ p * g (fill Λ 0 p) ^ 2) ≤ ρ p * cos _
      linarith only [mul_le_mul_of_nonneg_left hcos
        (show 0 ≤ ρ p from density_nonneg Λ 0 0 0 w β p)])
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_density Λ 0 0 0 hw hb)
    ((hg.moment hw hb 0 0 2).const_mul (r^2/2)), integral_const_mul] at h
  unfold gibbs resample
  rw [← mul_div_assoc,← div_self hm.ne',← sub_div]
  exact div_le_div_of_nonneg_right h hm.le

lemma diff_moment (hw : admissibleCore w₀ w) (hb : 0 < β)
    {g h : State → ℝ} (hg : Controlled Λ g) (hh : Controlled Λ h) :
    gibbs Λ w β (fun s => (g s - h s)^2) ≤
      2 * gibbs Λ w β (fun s => g s^2) + 2 * gibbs Λ w β (fun s => h s^2) := by
  have hm := mass_pos Λ 0 0 0 hw hb (vacuum_allowed hw)
  unfold gibbs resample
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,← integral_const_mul,
    ← integral_const_mul,← integral_add ((hg.moment hw hb 0 0 2).const_mul 2)
      ((hh.moment hw hb 0 0 2).const_mul 2)]
  apply div_le_div_of_nonneg_right _ hm.le
  apply integral_mono ((hg.sub hh).moment hw hb 0 0 2)
    (((hg.moment hw hb 0 0 2).const_mul 2).add ((hh.moment hw hb 0 0 2).const_mul 2))
  intro p
  dsimp only [Pi.add_apply]
  linarith only [mul_nonneg (density_nonneg Λ 0 0 0 w β p)
    (sq_nonneg (g (fill Λ 0 p) + h (fill Λ 0 p)))]

theorem orientation_of_edge (hw : admissibleCore w₀ w) (hb : 0 < β) (hC : 0 ≤ C)
    (he : EdgeBound (gibbs Λ w β) C β) :
    OrientationBound (gibbs Λ w β) (12*C) β := by
  intro x y
  have hx := omega_moment hb hC he x
  have hy := omega_moment hb hC he y
  have hxy := diff_moment hw hb (Controlled.rotation (Λ := Λ) x) (Controlled.rotation y)
  have hn := div_nonneg hC hb.le
  rw [mul_div_assoc]
  refine ⟨by linarith, ?_, ?_⟩
  · apply le_trans _ (gibbs_cosine_lower hw hb (Controlled.rotation x) 6)
    linarith
  · apply le_trans _ (gibbs_cosine_lower hw hb
      ((Controlled.rotation x).sub (Controlled.rotation y)) 6)
    linarith

end Orientation

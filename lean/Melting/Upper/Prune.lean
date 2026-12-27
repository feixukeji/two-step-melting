import Melting.Deletion
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Calculus.MeanValue

/-! A local truncation of the log partition function using successive
deletion. Each descent spends the entire size of the polymer. This will
provide the cutoff needed for the angular estimate without enumerating
ordered graphs in the truncated function. -/
noncomputable section
open Finset Real Metric Melting.Tree
open scoped Classical
namespace Melting.Upper.Prune

lemma right_half {z : ℂ} (h : ‖z‖ ≤ 1/2) : 1+z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  rw [Complex.add_re,Complex.one_re]
  linarith [(abs_le.mp ((Complex.abs_re_le_norm z).trans h)).1]

lemma log_lip {u v : ℂ} (hu : ‖u‖ ≤ 1/2) (hv : ‖v‖ ≤ 1/2) :
    ‖Complex.log (1+u) - Complex.log (1+v)‖ ≤ 2*‖u-v‖ := by
  apply (convex_closedBall (0:ℂ) (1/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => Complex.log (1+x)) (f' := fun x => (1+x)⁻¹) _ _ (by simpa using hv) (by simpa using hu)
  · intro x hx
    have hh : ‖x‖ ≤ 1/2 := by simpa using hx
    simpa only [Function.comp_def,mul_one] using (((Complex.hasDerivAt_log (right_half hh)).comp x
      ((hasDerivAt_id' x).const_add 1)).hasDerivWithinAt)
  · intro x hx
    rw [mem_closedBall,dist_zero_right] at hx
    have hh : (1:ℝ)/2 ≤ ‖1+x‖ := by
      have ht := norm_le_norm_sub_add (1:ℂ) (-x)
      rw [norm_one,sub_neg_eq_add,norm_neg] at ht
      linarith
    rw [norm_inv,inv_eq_one_div,div_le_iff₀ (by linarith : 0 < ‖1+x‖)]
    linarith

lemma exp_lip {u v : ℂ} {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖Complex.exp u - Complex.exp v‖ ≤ exp r * ‖u-v‖ := by
  apply (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Complex.exp) (f' := Complex.exp) _ _ (by simpa using hv) (by simpa using hu)
  · exact fun x _ => (Complex.hasDerivAt_exp x).hasDerivWithinAt
  · intro x hx
    rw [Complex.norm_exp,exp_le_exp]
    exact (Complex.re_le_norm _).trans (by simpa using hx)

variable {P X : Type} [DecidableEq X] [DecidableEq P]

def earlier (id : P → ℕ) (S : Finset P) (i : P) := S.filter (fun j => id j < id i)

lemma telescope (id : P → ℕ) (hid : Function.Injective id) (f : Finset P → ℝ)
    (B S : Finset P) :
    ∑ i ∈ S, (f (insert i (B ∪ earlier id S i)) - f (B ∪ earlier id S i)) =
      f (B ∪ S) - f B := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simp
    obtain ⟨i,hi,hmax⟩ := S.exists_max_image id hs
    have he (j) (hj : j ∈ S) : earlier id S j = earlier id (S.erase i) j := by
      ext k
      simp only [earlier,mem_filter,mem_erase]
      exact ⟨fun h => ⟨⟨fun he => (hmax j hj).not_gt (he ▸ h.2),h.1⟩,h.2⟩,
        fun h => ⟨h.1.2,h.2⟩⟩
    have h0 : earlier id S i = S.erase i := by
      ext k
      simp only [earlier,mem_filter,mem_erase]
      exact ⟨fun h => ⟨fun he => by rw [he] at h; exact lt_irrefl _ h.2,h.1⟩,
        fun h => ⟨h.2,lt_of_le_of_ne (hmax k h.2) (fun he => h.1 (hid he))⟩⟩
    rw [← sum_erase_add _ _ hi,h0,← union_insert,insert_erase hi]
    have hh := ih _ (erase_ssubset hi)
    have heq := sum_congr (s₁ := S.erase i) (s₂ := S.erase i)
      (f := fun j => f (insert j (B ∪ earlier id S j)) - f (B ∪ earlier id S j))
      (g := fun j => f (insert j (B ∪ earlier id (S.erase i) j)) - f (B ∪ earlier id (S.erase i) j))
      rfl (fun j hj => by rw [he j (mem_of_mem_erase hj)])
    rw [heq,hh]
    ring

variable (A : Polymer P X) (id : P → ℕ)

def links (D : Finset P) (i : P) := D \ A.away D i
def rest (D : Finset P) (i j : P) := A.away D i ∪ earlier id (links A D i) j

lemma rest_sub (D : Finset P) (i j : P) : rest A id D i j ⊆ D :=
  union_subset (filter_subset _ _) ((filter_subset _ _).trans sdiff_subset)

lemma not_rest {D : Finset P} {i j} (h : j ∈ links A D i) : j ∉ rest A id D i j := by
  simp [rest,earlier,(mem_sdiff.mp h).2]

lemma linked {D : Finset P} {i j} (h : j ∈ links A D i) :
    ¬Disjoint (A.sites i) (A.sites j) :=
  fun hd => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,hd⟩)

def logRatio (w : P → ℝ) (D : Finset P) (i : P) :=
  log (A.Z w (insert i D)) - log (A.Z w D)

lemma log_away (hid : Function.Injective id) (w : P → ℝ) (D : Finset P) (i : P) :
    ∑ j ∈ links A D i, logRatio A w (rest A id D i j) j =
      log (A.Z w D) - log (A.Z w (A.away D i)) := by
  have hh := telescope id hid (fun D => log (A.Z w D)) (A.away D i) (links A D i)
  have he : A.away D i ∪ links A D i = D := union_sdiff_of_subset (filter_subset _ _)
  rw [he] at hh
  exact hh

lemma log_total (hid : Function.Injective id) (w : P → ℝ) (D : Finset P) :
    ∑ i ∈ D, logRatio A w (earlier id D i) i = log (A.Z w D) := by
  simpa [logRatio] using telescope id hid (fun D => log (A.Z w D)) ∅ D

def term (w : P → ℂ) (k : ℕ) (D : Finset P) (i : P) : ℂ :=
  if A.size i ≤ k then Complex.log (1 + w i * Complex.exp
    (-(∑ j ∈ links A D i, term w (k-A.size i) (rest A id D i j) j))) else 0
termination_by k
decreasing_by have := A.pos i; omega

def tailSum (w : P → ℂ) (k : ℕ) (D : Finset P) (i : P) :=
  ∑ j ∈ links A D i, term A id w k (rest A id D i j) j

lemma term_eq (w : P → ℂ) (k : ℕ) (D : Finset P) (i : P) :
    term A id w k D i =
      if A.size i ≤ k then Complex.log
        (1 + w i * Complex.exp (-tailSum A id w (k-A.size i) D i)) else 0 := by
  rw [term]; rfl

end Melting.Upper.Prune

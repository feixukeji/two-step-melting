import Melting.Upper.ActivityDomain

noncomputable section
open Orientation Finset Real Metric Melting.Tree
open scoped Classical ComplexConjugate
namespace Melting.Upper.Twist

variable {m n : ℕ} {κ K C t : ℝ} (hk : 1 ≤ κ) (hu : κ ≤ K)
def seqNo (i : Obj m) := (Fintype.equivFin (Obj m) i).val
lemma seqNo_inj (m : ℕ) : Function.Injective (seqNo (m := m)) :=
  Fin.val_injective.comp (Fintype.equivFin (Obj m)).injective

def pole (i : Obj m) := (site_nonempty i).choose
lemma pole_mem (i : Obj m) : pole i ∈ (polymers (hex m)).sites i := (site_nonempty i).choose_spec
def budget (i : Obj m) := (polymers (hex m)).budget 8 i
lemma budget_pos (i : Obj m) : 0 ≤ budget i := (polymers (hex m)).budget_nonneg _ _

def layer (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (t : ℝ) (j : ℕ) (i : Obj m) (X : Bonds m) :=
  Prune.piece seqNo (polymers (hex m)) (activityAt hk hu n t X) univ i j
def envelope (j : ℕ) (i : Obj m) := budget i * exp (-(j:ℝ))
lemma envelope_pos (j : ℕ) (i : Obj m) : 0 ≤ envelope j i :=
  mul_nonneg (budget_pos _) (exp_nonneg _)

lemma layer_bound (H : Parameters K t C n) {X : Bonds m} (hx : Thin X) (i : Obj m) (j : ℕ) :
    ‖layer hk hu n t j i X‖ ≤ envelope j i :=
  Prune.consecutive _ (sparse m) (valid_activity hk hu H hx) j _ _

lemma layer_holo (H : Parameters K t C n) {s : Set ℂ} (hs : IsOpen s)
    {X : ℂ → Bonds m} (hd : DifferentiableOn ℂ X s) (hx : ∀ z ∈ s, Thin (X z))
    {R : ℝ} (hr : ∀ z ∈ s, ‖X z‖ ≤ R) (i : Obj m) (j : ℕ) :
    DifferentiableOn ℂ (fun z => layer hk hu n t j i (X z)) s := by
  have hv := fun z hz => valid_activity hk hu H (hx z hz)
  have hh := activity_holo hk hu H hs hd hx hr
  exact (Prune.term_holo seqNo (sparse m) hv hh _ _ _).sub
    (Prune.term_holo seqNo (sparse m) hv hh _ _ _)

lemma layer_controlled (H : Parameters K t C n) (j : ℕ) (i : Obj m) :
    Cauchy.Controlled (layer hk hu n t j i) (envelope j i) := by
  constructor
  · intro x
    apply Complex.conj_eq_iff_im.mp
    change conj (layer hk hu n t j i (liftArray x)) = _
    have h := Prune.term_real (sparse m) (valid_real hk hu H x) seqNo
    change _ = layer hk hu n t j i (liftArray x)
    simp only [layer,Prune.piece,activity_real,map_sub,h]
  · intro x y hy
    have h1 (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : ‖z • Cauchy.ReEmbed y‖ ≤ 1 := by
      rw [norm_smul,Cauchy.reEmbed_norm]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (show ‖z‖ ≤ 1 by simpa using (mem_ball.mp hz).le)).trans hy
    have hh (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : Thin (Cauchy.line x y z) := by
      intro e
      apply (imaginary_le _ (x e)).trans
      change ‖liftR (x e) + (z • Cauchy.ReEmbed y) e - liftR (x e)‖ ≤ _
      rw [add_sub_cancel_left]
      exact (norm_le_pi_norm _ _).trans (h1 z hz)
    exact ⟨layer_holo hk hu H isOpen_ball (X := Cauchy.line x y)
      (by unfold Cauchy.line; fun_prop) hh
      (R := ‖Cauchy.ReEmbed x‖+1) (fun z hz => (norm_add_le _ _).trans (add_le_add le_rfl (h1 z hz))) i j,
      fun z hz => layer_bound hk hu H (hh z hz) i j⟩

lemma layer_gradient (n : ℕ) (t : ℝ) (j : ℕ) (i : Obj m)
    (X Y : Bonds m) (v : Disp (hex m))
    (h : ∀ e : EdgeSet m, grid (pole i) (tail e) ≤ j+1 →
      X e = Y e + liftR (link v e)) :
    layer hk hu n t j i X = layer hk hu n t j i Y := by
  let A := polymers (hex m)
  have he (k : ℕ) (hk' : k ≤ j+1) (D : Finset (Obj m)) :
      Prune.term A seqNo (activityAt hk hu n t X) k D i =
        Prune.term A seqNo (activityAt hk hu n t Y) k D i := by
    apply Prune.term_depends seqNo grid grid_triangle part_diameter _ _ _ _ _ _ (pole_mem i)
    intro p hp
    apply activity_gradient hk hu _ _ _ _ _ v
    intro a ha
    apply h
    apply le_trans _ hk'
    apply hp
    change tail a ∈ p.val.biUnion (vertices _)
    rw [vertices_eq]
    exact mem_biUnion.mpr ⟨a,ha,mem_insert_self _ _⟩
  exact congrArg₂ (· - ·) (he (j+1) le_rfl _) (he j (Nat.le_succ _) _)

def initialLog (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (t : ℝ) (k : ℕ) (X : Field m) :=
  ∑ j ∈ range k, ∑ i : Obj m, layer hk hu n t j i (liftArray X)
def Z (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (t : ℝ) (X : Field m) :=
  (polymers (hex m)).Z (realAt hk hu n t X) univ

lemma Z_pos (H : Parameters K t C n) (X : Field m) : 0 < Z hk hu n t X :=
  (Polymer.deletion (valid_real hk hu H X) site_nonempty univ (small _)).1

lemma log_err (H : Parameters K t C n) (k : ℕ) (X : Field m) :
    ‖initialLog hk hu n t k X - (log (Z hk hu n t X):ℂ)‖ ≤
      (∑ i : Obj m, budget i)*exp (-(k:ℝ)) := by
  unfold initialLog layer
  simp_rw [activity_real]
  rw [Prune.sum_pieces]
  exact Prune.partial_error (sparse m) (valid_real hk hu H X) seqNo (seqNo_inj m) k univ

lemma sum_budget (m : ℕ) (f : T → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ i : Obj m, budget i * f (pole i) ≤ ∑ x ∈ square 0 (m+1), f x := by
  have he (i : Obj m) (_ : i ∈ univ) : pole i ∈ square 0 (m+1) :=
    part_square i _ (pole_mem i)
  rw [← sum_fiberwise_of_maps_to he]
  apply sum_le_sum
  intro x _
  let A := polymers (hex m)
  have hsub : (univ.filter fun i : Obj m => pole i = x) ⊆ A.atSite univ x := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2 ▸ pole_mem i⟩
  have hb : (∑ i ∈ univ.filter fun i : Obj m => pole i = x, budget i) ≤ 1 := by
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => budget_pos i)).trans
    exact ((small univ).2.2 x).trans (by norm_num)
  apply le_trans _ (mul_le_of_le_one_left (hf x) hb)
  rw [sum_mul]
  exact sum_le_sum fun i hi => by rw [(mem_filter.mp hi).2]

end Melting.Upper.Twist

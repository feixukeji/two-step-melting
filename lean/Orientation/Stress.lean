import Orientation.Korn
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Lp.lpSpace

/-! Hahn–Banach on the scalar extension field. Every test on closed distortions
has a stress representative with volume-independent norm. -/
noncomputable section
open Function Real
open scoped ENNReal
namespace Orientation

abbrev StressSpace := lp (fun _ : Edge => ℝ) 2

lemma cauchy_edges (D : Finset Edge) (G X : Edge → V) :
    (∑ e ∈ D, dot (G e) (X e))^2 ≤ (∑ e ∈ D, sq (G e)) * ∑ e ∈ D, sq (X e) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (D ×ˢ (Finset.univ : Finset Axis))
    (fun i => coord (G i.1) i.2) (fun i => coord (X i.1) i.2)
  simpa [Finset.sum_product,Fin.sum_univ_two,coord,sq,dot,pow_two] using h

structure Lift (y : StressSpace) (X : Edge → V) : Prop where
  finite : HasFiniteSupport X
  closed : ∀ f, curl X f = 0
  proj : ∀ e, P X e = y e

namespace Lift
variable {y z : StressSpace} {X Y : Edge → V}

lemma add (h : Lift y X) (k : Lift z Y) : Lift (y+z) (X+Y) := by
  refine ⟨h.finite.add k.finite,?_,?_⟩
  · intro f
    rw [← show curl X f + curl Y f = 0 by rw [h.closed,k.closed,add_zero]]
    simp only [curl,Pi.add_apply]
    split <;> abel
  · intro e
    rw [lp.coeFn_add,Pi.add_apply,← h.proj,← k.proj]
    simp [P,dot]
    ring

lemma smul (h : Lift y X) (r : ℝ) : Lift (r • y) (r • X) := by
  refine ⟨?_,?_,?_⟩
  · exact h.finite.comp (g := fun v => r • v) (smul_zero _)
  · intro f
    have he : curl (r • X) f = r • curl X f := by
      simp only [curl,Pi.smul_apply]
      split <;> simp [smul_add,smul_sub]
    rw [he,h.closed,smul_zero]
  · intro e
    rw [lp.coeFn_smul,Pi.smul_apply,← h.proj]
    simp [P,dot]
    ring

lemma unique (h : Lift y X) (k : Lift y Y) : X = Y := by
  have hh : Lift 0 (X-Y) := by simpa [sub_eq_add_neg] using h.add (k.smul (-1))
  apply sub_eq_zero.mp
  apply rigid hh.finite.toFinset _ _ _ hh.closed
  · intro e he
    simpa [support] using he
  · exact hh.proj

lemma estimate (h : Lift y X) (D : Finset Edge) (G : Edge → V) :
    ‖∑ e ∈ D, dot (G e) (X e)‖ ≤ (2 * √(∑ e ∈ D, sq (G e))) * ‖y‖ := by
  let S := D ∪ h.finite.toFinset
  have ho (e : Edge) (he : e ∉ S) : X e = 0 := by
    by_contra hn
    exact he (Finset.mem_union_right _ (h.finite.mem_toFinset.mpr hn))
  have hn : ‖y‖^2 = ∑ e ∈ S, P X e ^ 2 := by
    have hh := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) y
    have ht : ‖y‖ ^ 2 = ∑' e, y e ^ 2 := by simpa [Real.norm_eq_abs] using hh
    rw [ht,tsum_eq_sum (s := S)]
    · simp_rw [h.proj]
    · intro e he
      rw [← h.proj]
      simp [P,dot,ho e he]
  have hx := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left (s₁ := D)
      (s₂ := h.finite.toFinset)) (fun e _ _ => sq_nonneg' (X e))).trans (korn_finset S X ho h.closed)
  rw [← hn] at hx
  have hg : 0 ≤ ∑ e ∈ D, sq (G e) := Finset.sum_nonneg fun _ _ => sq_nonneg' _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Real.norm_eq_abs,sq_abs,mul_pow,mul_pow,Real.sq_sqrt hg]
  exact (cauchy_edges D G X).trans (by linarith only [mul_le_mul_of_nonneg_left hx hg])

end Lift

def projected : Submodule ℝ StressSpace where
  carrier := {y | ∃ X, Lift y X}
  zero_mem' := by
    refine ⟨0,?_,?_,?_⟩
    · simp [HasFiniteSupport]
    · rintro ⟨x,c⟩
      cases c <;> simp [curl]
    · intro e
      simp [P,dot]
  add_mem' := by
    rintro y z ⟨X,h⟩ ⟨Y,k⟩
    exact ⟨X+Y,h.add k⟩
  smul_mem' := by
    rintro r y ⟨X,h⟩
    exact ⟨r • X,h.smul r⟩

lemma lift_exists (y : projected) : ∃ X, Lift y.val X := y.property

def recover (y : projected) := Classical.choose (lift_exists y)
lemma recovered (y : projected) : Lift y.val (recover y) := Classical.choose_spec (lift_exists y)

def work (D : Finset Edge) (G : Edge → V) : projected →ₗ[ℝ] ℝ where
  toFun y := ∑ e ∈ D, dot (G e) (recover y e)
  map_add' y z := by
    rw [(recovered (y+z)).unique ((recovered y).add (recovered z)),← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [dot]
    ring
  map_smul' r y := by
    rw [(recovered (r • y)).unique ((recovered y).smul r)]
    simp only [RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [dot]
    ring

theorem stress_extension (D : Finset Edge) (G : Edge → V) :
    ∃ φ : StressSpace →L[ℝ] ℝ, ‖φ‖ ≤ 2 * √(∑ e ∈ D, sq (G e)) ∧
      ∀ (y : StressSpace) (X : Edge → V), Lift y X → φ y = ∑ e ∈ D, dot (G e) (X e) := by
  let C := 2 * √(∑ e ∈ D, sq (G e))
  have hb (y : projected) : ‖work D G y‖ ≤ C * ‖y‖ := (recovered y).estimate D G
  obtain ⟨φ,hφ,hN⟩ := exists_extension_norm_eq projected ((work D G).mkContinuous C hb)
  refine ⟨φ,hN.le.trans ((work D G).mkContinuous_norm_le (by positivity) hb),fun y X h => ?_⟩
  let z : projected := ⟨y,X,h⟩
  change φ z.val = _
  rw [hφ z]
  change ∑ e ∈ D, dot (G e) (recover z e) = _
  rw [(recovered z).unique h]

end Orientation

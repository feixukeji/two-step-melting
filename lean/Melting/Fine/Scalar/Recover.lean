import Melting.Fine.Scalar.Korn
import Melting.Fine.Scalar.Sum
import Melting.Upper.Rotation

/-! A universal, translation covariant local recovery map for each
relative position of a bond and an anchor. -/
noncomputable section
open Orientation Real Finset
open Melting.Upper (grid_le grid_self grid_triangle grid_symm square mem_square)
namespace Melting.Fine.Scalar
local notation "ρ" => Melting.Upper.grid

lemma extend_row {E D : Type} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (A : E →ₗ[ℝ] D) (b : E →ₗ[ℝ] ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x, |b x| ≤ C*‖A x‖) :
    ∃ g : D →ₗ[ℝ] ℝ, (∀ x, g (A x) = b x) ∧ ∀ y, |g y| ≤ C*‖y‖ := by
  obtain ⟨i,hi⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have he (x : LinearMap.range A) : A (i x) = x.val :=
    congrArg Subtype.val (LinearMap.congr_fun hi x)
  let f := (b.comp i).mkContinuous C (fun x => by
    simpa only [LinearMap.comp_apply,Real.norm_eq_abs,he,Submodule.norm_coe] using h (i x))
  obtain ⟨g,hg,hn⟩ := exists_extension_norm_eq (LinearMap.range A) f
  refine ⟨g.toLinearMap,fun x => ?_,fun y => ?_⟩
  · change g (A.rangeRestrict x).val = _
    rw [hg]
    change b (i (A.rangeRestrict x)) = b x
    have hh := h (i (A.rangeRestrict x) - x)
    rw [map_sub,map_sub,he,show (A.rangeRestrict x).val = A x from rfl,sub_self,norm_zero,mul_zero,
      abs_nonpos_iff,sub_eq_zero] at hh
    exact hh
  · rw [← Real.norm_eq_abs]
    apply (g.le_opNorm y).trans
    rw [hn]
    exact mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hc _) (norm_nonneg _)

abbrev Sheet := T → Channel → ℝ
abbrev Patch (d : ℕ) := ↥(square 0 (d+4)) → Channel → ℝ
def window (d : ℕ) (x : T) : Sheet →ₗ[ℝ] Patch d where
  toFun Y z := Y (z.val+x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def readEnergy (w β : ℝ) (d : ℕ) : (Edge → V) →ₗ[ℝ] Patch d where
  toFun X z := out w β X z
  map_add' X Y := by
    funext z i
    cases i
    · simp [out,P,dot]; ring
    · simp [out,coord,curl]; split_ifs <;> simp <;> ring
  map_smul' c X := by
    funext z i
    cases i
    · simp [out,P,dot]; ring
    · simp [out,coord,curl]; split_ifs <;> simp <;> ring

def deltaRot (i : Fin 3) (u : T) : (Edge → V) →ₗ[ℝ] ℝ where
  toFun X := twist X (0,i) - twist X (u,0)
  map_add' _ _ := by simp [twist,dot]; ring
  map_smul' _ _ := by simp [twist,dot]; ring

variable {w β : ℝ}
lemma recovery (hw : 0 < w) (hb : 0 < β) (i : Fin 3) (u : T) :
    ∃ g : Patch (ρ 0 u) →ₗ[ℝ] ℝ,
      (∀ X, g (readEnergy w β (ρ 0 u) X) = twist X (0,i)-twist X (u,0)) ∧
      ∀ y, |g y| ≤ 2000*((ρ 0 u:ℝ)+1)*costScale w β*‖y‖ := by
  apply extend_row (readEnergy w β (ρ 0 u)) (deltaRot i u)
    (by have := costScale_nn w β; positivity)
  intro X
  rw [mul_assoc _ (costScale w β)]
  apply twist_diff hw hb _ i u le_rfl
  intro x hx j
  let z : ↥(square 0 (ρ 0 u+4)) := ⟨x,mem_square.mpr hx⟩
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (readEnergy w β _ X z) j).trans (norm_le_pi_norm _ z)

def restore (hw : 0 < w) (hb : 0 < β) (u : T) (e : Edge) : Sheet →ₗ[ℝ] V :=
  let l : Sheet →ₗ[ℝ] ℝ := (√β)⁻¹ • ((LinearMap.proj (Sum.inl e.2 : Channel)).comp
    (LinearMap.proj e.1 : Sheet →ₗ[ℝ] (Channel → ℝ)))
  let r := (recovery hw hb e.2 (u-e.1)).choose.comp (window (ρ 0 (u-e.1)) e.1)
  Strain.coords.comp (l.smulRight (dir e) + r.smulRight (J (dir e)))

def slide (x : T) (X : Edge → V) (e : Edge) := X (e.1+x,e.2)

lemma slide_dir (x : T) (e : Edge) : dir (e.1+x,e.2) = dir e := by
  obtain ⟨y,i⟩ := e
  fin_cases i <;> simp [dir,head,tail,add_right_comm _ x]

lemma slide_energy (x : T) (X : Edge → V) (y : T) :
    out w β (slide x X) y = out w β X (y+x) := by
  funext i
  have hd (i : Fin 3) : dir (y+x,i) = dir (y,i) := slide_dir x (y,i)
  cases i
  · simp [out,P,slide,hd]
  · simp [out,curl,slide,add_right_comm _ x]

lemma restore_eq (hw : 0 < w) (hb : 0 < β) (u : T) (e : Edge) (X : Edge → V) :
    restore hw hb u e (out w β X) =
      Strain.coords (X e) - twist X (u,0) • Strain.coords (J (dir e)) := by
  obtain ⟨x,i⟩ := e
  have he : window (ρ 0 (u-x)) x (out w β X) =
      readEnergy w β (ρ 0 (u-x)) (slide x X) := funext fun _ => (slide_energy _ _ _).symm
  have ht (y : T) (j : Fin 3) : twist (slide x X) (y,j) = twist X (y+x,j) := by
    simp only [twist,slide,show dir (y+x,j) = dir (y,j) from slide_dir x (y,j)]
  have hp := orthogonal_projection (dir (x,i)) (X (x,i))
  rw [dir_sq,one_smul] at hp
  simp only [restore,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smulRight_apply,
    LinearMap.smul_apply,LinearMap.proj_apply,he,(recovery hw hb i _).choose_spec.1,ht,
    zero_add,sub_add_cancel]
  change Strain.coords (((√β)⁻¹*(√β*P X (x,i))) • dir (x,i) + _) = _
  rw [inv_mul_cancel_left₀ (by positivity),sub_smul,← add_sub_assoc]
  rw [show P X (x,i) • dir (x,i) + twist X (x,i) • J (dir (x,i)) = X (x,i) from hp,
    map_sub,map_smul]

lemma grid_sub (x y : T) : ρ 0 (y-x) = ρ x y := by
  simp [Melting.Upper.grid,boxDist]

lemma restore_bound (hw : 0 < w) (hb : 0 < β) (u : T) (e : Edge) (Y : Sheet)
    {C : ℝ} (hc : 0 ≤ C) {n : ℕ} (hn : ρ e.1 u ≤ n)
    (h : ∀ z, ρ e.1 z ≤ n+4 → ∀ i, |Y z i| ≤ C) :
    ‖restore hw hb u e Y‖ ≤ 5000*(n+1)*costScale w β*C := by
  have hy : ‖window (ρ 0 (u-e.1)) e.1 Y‖ ≤ C := by
    apply (pi_norm_le_iff_of_nonneg hc).mpr
    intro z
    apply (pi_norm_le_iff_of_nonneg hc).mpr
    intro i
    rw [Real.norm_eq_abs]
    apply h
    rw [← grid_sub,add_sub_cancel_right]
    exact (mem_square.mp z.prop).trans (by rw [grid_sub]; omega)
  have hh := (recovery hw hb e.2 (u-e.1)).choose_spec.2 (window _ e.1 Y)
  have hp := costScale_nn w β
  have hi : (ρ 0 (u-e.1):ℝ) ≤ n := by rw [grid_sub]; exact_mod_cast hn
  have h₁ : ‖Strain.coords (dir e)‖ ≤ 2 := by
    have ht := Melting.Upper.Twist.norm_coords (dir e)
    rw [dir_sq] at ht
    change ‖latticeCoords (dir e)‖ ≤ _
    nlinarith
  have h₂ : ‖Strain.coords (J (dir e))‖ ≤ 2 := Melting.Upper.Twist.tangent_bound e
  have ha : |(√β)⁻¹*Y e.1 (.inl e.2)| ≤ costScale w β*C := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (√β)⁻¹)]
    exact mul_le_mul (le_add_of_nonneg_right (by positivity)) (h e.1 (by simp) _)
      (abs_nonneg _) hp
  simp only [restore,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smulRight_apply,
    LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,map_add,map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  grw [h₁,h₂,ha,hh,hy,hi]
  linarith only [mul_nonneg hp hc,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (mul_nonneg hp hc)]

end Melting.Fine.Scalar

import Melting.Fine.Scalar.Cells

/-! Identification of the linearized control with the actual finite-box
charge response. The source is projected before the nonlinear correction. -/
noncomputable section
open Real Orientation Finset Filter MeasureTheory Melting.Upper.Block
open scoped RealInnerProductSpace Topology Classical
namespace Melting.Fine.Scalar
open Strain
variable {n : ℕ} {w β r : ℝ}

lemma gen_positive (hw : 0 < w) (hb : 0 < β) (Λ : Region) (h : Face → V) (s : ℝ) :
    0 < gen h Λ w β s := by
  rw [gen_eq,integral_pos_iff_support_of_nonneg (fun z => mul_nonneg
    (density_nonneg Λ 0 0 0 _ _ z) (exp_nonneg _)) (tilted_int h hw hb Λ s)]
  simp [Function.support,density_zero hw hb,exp_ne_zero,NeZero.ne (reference Λ)]

lemma derivatives {g : ℝ → ℝ} {m : ℝ} (c d : ℝ) (hg : ContDiff ℝ 2 g)
    (hp : ∀ s, 0 < g s) (he : ∀ s, g (-s) = g s)
    (h₂ : deriv (deriv g) 0 = m*g 0) :
    let p := fun s => log (g s) - s^2/2*d - log c
    (∀ s, HasDerivAt p (deriv p s) s) ∧ HasDerivAt (deriv p) (m-d) 0 := by
  intro p
  have hf := hg.differentiable (by norm_num)
  have h₀ : deriv g 0 = 0 := by
    have ht := ((hf (-0)).hasDerivAt.comp 0 (hasDerivAt_id' (0:ℝ)).neg)
    simp only [Function.comp_def,he,neg_zero,mul_neg,mul_one] at ht
    exact neg_eq_self.mp (ht.unique (hf 0).hasDerivAt)
  have hd (s : ℝ) : HasDerivAt p (deriv g s/g s - s*d) s := by
    have h := ((((hf s).hasDerivAt.log (hp s).ne').sub
      ((((hasDerivAt_id' s).pow 2).div_const 2).mul_const d)).sub_const (log c))
    convert h using 1
    norm_num
  refine ⟨fun s => by rw [(hd s).deriv]; exact hd s,?_⟩
  rw [show deriv p = fun s => deriv g s/g s - s*d from funext fun s => (hd s).deriv]
  have hh := (((hg.differentiable_deriv_two 0).hasDerivAt.div (hf 0).hasDerivAt
    (hp 0).ne').sub ((hasDerivAt_id' (0:ℝ)).mul_const d))
  rw [h₂,h₀,mul_zero,sub_zero,one_mul,show m*g 0*g 0/g 0^2 = m by
    have := hp 0; field_simp] at hh
  exact hh

structure Parameters (w β r : ℝ) : Prop where
  hw : 0 < w
  hb : 0 < β
  hr : 0 < r
  hu : r ≤ π
  hc : Strain.rate w β ≤ π*r

namespace Parameters
variable (p : Parameters w β r)

def A (n : ℕ) := frame n p.hw p.hb p.hc
def N (n : ℕ) := (p.A n).noise (EuclideanSpace.basisFun (Index n) ℝ)
def V₀ (n : ℕ) (h : Face → V) := (p.A n).proj (source n w β h)

lemma tilt_part (h : Face → V) (v : Bonds n) (hv : (p.A n).K v = p.V₀ n h) (s : ℝ) :
    part (reference (domain n)) (bondsAt _) (action _ w β) (s • v) =
      exp (-(s^2/2*‖p.V₀ n h‖^2)) * gen h (domain n) w β s := by
  rw [part,gen_eq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have hi : ⟪(p.A n).K v,(p.A n).K (bondsAt _ z)⟫ = -probe h (domain n) w β z := by
    rw [hv,V₀,Frame.proj_orth]
    exact probe_inner p.hw p.hb h z
  have ht := (p.A n).norm (bondsAt _ z+s • v)
  rw [map_add,map_smul,norm_add_sq_real,(p.A n).norm,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_right,real_inner_comm,hi,hv] at ht
  have hz : law (domain n) w β z = exp (-action _ w β (bondsAt _ z)) :=
    congrFun (original_law_eq (domain n) p.hw p.hb).symm z
  rw [wt,hz,← exp_add,← exp_add]
  exact congrArg exp (by linarith only [ht])

lemma walk_gen (n : ℕ) {f : Output n → ℝ}
    (hf : ∀ x, f ((p.A n).K x) = waves (coeffs _ r) (freq _) x)
    (h : Face → V) : ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ,
      Tendsto (fun l => ((p.N n).walk (mesh l))^[l] f (s • p.V₀ n h)) atTop
        (𝓝 (exp (log (gen h (domain n) w β s) - s^2/2*‖p.V₀ n h‖^2 - log c))) := by
  obtain ⟨c,hc,he⟩ := partition_expansion (domain n) p.hw p.hb p.hr p.hu p.hc
  obtain ⟨v,hv⟩ := (p.A n).image_proj (source n w β h)
  refine ⟨c,hc,fun s => ?_⟩
  have ht := (p.A n).shift_limit (EuclideanSpace.basisFun (Index n) ℝ)
    (summable_coeffs _ p.hr p.hu) hf (s • v)
  change (p.A n).K v = p.V₀ n h at hv
  rw [map_smul,hv] at ht
  rw [exp_sub,exp_log hc,exp_sub,exp_log (gen_positive p.hw p.hb _ _ _),
    div_eq_inv_mul (gen _ _ _ _ _) (exp _),← exp_neg,← tilt_part p h v hv,he,
    mul_div_cancel_left₀ _ hc.ne']
  exact ht

end Parameters

structure Potential (p : Parameters w β r) (n : ℕ) where
  F : Jet (Output n)
  U : Output n → Output n →ₗ[ℝ] Output n
  B : ℝ
  C : ℝ
  regular : Regular B 0 F
  hess : Hessian F U C
  eval : ∀ x, exp (F.val ((p.A n).K x)) = waves (coeffs _ r) (freq _) x

namespace Potential
variable {p : Parameters w β r} (L : Potential p n)

theorem response (h : Face → V) :
    let v := p.V₀ n h
    ∃ Y Z : ∀ m, History m (Signs (Index n)) → Output n,
      (∀ m, 0 < m → (p.N n).Response L.F L.U v m (Y m) (Z m)) ∧
      Tendsto (fun m => ‖v‖^2 + ⟪avg (Z m),v⟫) atTop
        (𝓝 ((2*β*w)^2 * moment (domain n) w β h)) := by
  intro v
  obtain ⟨c,_,hc⟩ := p.walk_gen n (f := exp ∘ L.F.val) L.eval h
  obtain ⟨hg,hh⟩ := gen_second (Λ := domain n) p.hw p.hb h
  rw [← mul_assoc,← gen_zero h] at hh
  obtain ⟨h₁,h₂⟩ := derivatives c (‖v‖^2) hg (gen_positive p.hw p.hb _ _)
    (gen_even p.hw h) hh
  let B := max L.B (∑ i, ‖(p.N n).ξ i‖)
  have hb : Regular B 0 L.F :=
    { L.regular with
      top := fun x => (L.regular.top x).trans (le_max_left _ _)
      size := fun x => (L.regular.size x).trans (le_max_left _ _) }
  have hi (i) : ‖(p.N n).ξ i‖ ≤ B :=
    (single_le_sum (f := fun i => ‖(p.N n).ξ i‖) (fun _ _ => norm_nonneg _)
      (mem_univ i)).trans (le_max_right _ _)
  obtain ⟨Y,Z,hY,hZ⟩ := (p.N n).response_limit hb L.hess hi v hc h₁ h₂
  have ht := hZ.const_add (‖v‖^2)
  rw [show ∀ a b : ℝ, a+(b-a) = b by intros; ring] at ht
  exact ⟨Y,Z,hY,ht⟩

end Potential
end Melting.Fine.Scalar

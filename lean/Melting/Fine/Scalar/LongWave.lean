import Melting.Fine.Scalar.Plane

/-! Projection of the two mean face channels. The transverse estimate
for actual moments also controls the free projection, by contraction
of the linearized response. -/
noncomputable section
open Orientation Real Filter Finset
open scoped Topology Classical RealInnerProductSpace
namespace Melting.Fine.Scalar

variable {w β r L : ℝ} {n m : ℕ} {p q : ℝ → ℝ} {X Y : Family}

lemma Noise.act_third {I E : Type} [Fintype I] [Nonempty I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NeZero m] (N : Noise I E)
    {F : Jet E} {U : E → E →ₗ[ℝ] E} {C : ℝ} (hu : Hessian F U C)
    (Y : History m I → E) (v : E) (Z : History m I → E) (hz : N.act U Y v Z = Z) :
    3*‖Z‖ ≤ ‖v‖ := by
  have ht : ‖N.act U Y v Z‖ ≤ 1/4 * (‖v‖ + ‖Z‖) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro ω
    have hh := (hu.small (Y ω) (v+N.T (predict Z ω))).trans
      ((norm_add_le _ _).trans (add_le_add le_rfl ((N.contraction _).trans (predict_norm Z ω))))
    unfold Noise.act
    linarith only [hh]
  rw [hz] at ht; linarith

lemma Potential.response_lower {P : Parameters w β r} (G : Potential P n) (h : Face → V) :
    ‖P.V₀ n h‖^2 / 2 ≤ (2*β*w)^2 * moment (domain n) w β h := by
  obtain ⟨Y,Z,hY,hZ⟩ := G.response h
  apply ge_of_tendsto hZ
  filter_upwards [eventually_gt_atTop 0] with m hm
  let _ : NeZero m := ⟨hm.ne'⟩
  have hv := (P.N n).act_third G.hess (Y m) _ (Z m) (hY m hm).2
  have ht := (abs_real_inner_le_norm (avg (Z m)) (P.V₀ n h)).trans
    (mul_le_mul_of_nonneg_right (avg_pi_le _) (norm_nonneg _))
  linarith only [(abs_le.mp ht).1,mul_le_mul_of_nonneg_right hv (norm_nonneg (P.V₀ n h)),
    sq_nonneg ‖P.V₀ n h‖]

lemma Near.const_smul (h : Near X Y) (c : ℝ) : Near (c • X) (c • Y) :=
  h.scale (a := fun _ => c) (C := |c|+1) (by positivity) (.of_forall fun _ => by linarith)

lemma near_cancel {c : ℝ} (hc : 0 < c) (h : Near (c • X) (c • Y)) : Near X Y := by
  simpa only [inv_smul_smul₀ hc.ne'] using h.const_smul c⁻¹

lemma act_const_smul (D : Ops) (c : ℝ) (F : Family) :
    act D (c • F) = c • act D F := act_smul D (fun _ => c) F

def cross (s : Point) := J (ray s)

namespace Gas.Warm
variable (h : Warm w β r L)
lemma transverse_bound (ht : Tone p q) {k : V} (hk : k ≠ 0) (n : ℕ) :
    ‖h.p.V₀ n (planeTest q k (J (direction k)))‖ ≤
      (2*β*w)*√(transConst w/β)*length k*width n := by
  have hw := h.p.hw
  have hb := h.p.hb
  have hl := length_pos hk
  have hc := transConst_pos hw
  have ht' := transverse_moment (Λ := domain n) hw hb ht.profile
    (unit_J (direction_unit hk)) (dir_orthogonal k) hk
  have hu := ((model h n).response_lower _).trans
    (mul_le_mul_of_nonneg_left ht' (sq_nonneg _))
  rw [domain,box_size,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at hu
  have hs := width_pos n
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity),length_sq,width]
  rw [mul_div_right_comm (transConst w) (Orientation.sq k)] at hu
  linarith only [hu]

lemma transverse (ht : Tone p q) : Near (act h.p.projection (plane q cross)) 0 := by
  have he := signal_near ht w β (e := cross) (ray_unit.mono fun _ hs => unit_J hs)
  have hh : Near (act h.p.projection (signal w β q cross)) 0 := by
    apply near_size _ (2*β*w*√(transConst w/β))
    filter_upwards [eventually_k (P := fun k => k ≠ 0) self_mem_nhdsWithin] with s hs
    have hw := h.p.hw
    have hb := h.p.hb
    have hl := length_pos hs
    apply rms_bound (by positivity)
    intro ω
    exact h.transverse_bound ht hs _
  have hh' := (he.symm.act h.p.projection_le).trans hh
  rw [act_const_smul] at hh'
  apply near_cancel (strength_pos h.p.hw h.p.hb)
  rwa [smul_zero]

lemma longitudinal (ht : Tone p q) : Near (act h.p.projection (plane q ray)) (plane q ray) := by
  let G : Family := fun s _ => energyMap _ w β (Strain.lifted (Strain.trial p s.1) _)
  have hh : Near (strength w β • plane q ray) G :=
    (signal_near ht w β ray_unit).symm.trans (longitudinal_near ht w β)
  have he : act h.p.projection G = G := by
    funext s ω; exact (h.p.A s.2.1).proj_K (Strain.lifted (Strain.trial p s.1) _)
  have hv := hh.act h.p.projection_le
  rw [he,act_const_smul] at hv
  exact near_cancel (strength_pos h.p.hw h.p.hb) (hv.trans hh.symm)

lemma projected_signal (ht : Tone p q) :
    Near (act h.p.projection (signal w β q ray)) (strength w β • plane q ray) := by
  have h₁ := (signal_near ht w β ray_unit).act h.p.projection_le
  rw [act_const_smul] at h₁
  exact h₁.trans ((h.longitudinal ht).const_smul _)

lemma face_projection (ht : Tone p q) (e : V) :
    Near (act h.p.projection (plane q (fun _ => e)))
      (fun s => dot e (ray s) • plane q ray s) := by
  let a := fun s => dot e (ray s)
  let b := fun s => dot e (cross s)
  have hb (v) (hv : Orientation.sq v = 1) : |dot e v| ≤ length e+1 := by
    apply le_trans _ (le_add_of_nonneg_right zero_le_one)
    apply le_sqrt_of_sq_le
    rw [sq_abs]
    exact (sq_dot_le _ _).trans_eq (by rw [hv,mul_one])
  have hp : 0 < length e+1 := add_pos_of_nonneg_of_pos (sqrt_nonneg _) one_pos
  have h₁ := (h.longitudinal ht).scale (a := a) hp (ray_unit.mono fun _ hs => hb _ hs)
  have h₂ := (h.transverse ht).scale (a := b) hp
    (ray_unit.mono fun _ hs => hb _ (unit_J hs))
  have hh := h₁.add h₂
  have he : ∀ᶠ s in bulk, plane q (fun _ => e) s =
      a s • plane q ray s + b s • plane q cross s := by
    filter_upwards [ray_unit] with s hs
    have hd := orthogonal_projection (ray s) e
    rw [hs,one_smul,show dot (ray s) e = a s by simp [a,dot]; ring,
      show dot (J (ray s)) e = b s by simp [b,cross,dot]; ring] at hd
    funext ω
    change mult _ _ (faceVec _ e) = a s • mult (pulse q s) _ (faceVec _ (ray s)) +
      b s • mult (pulse q s) _ (faceVec _ (cross s))
    conv_lhs => rw [← hd,map_add,map_smul,map_smul,map_add,map_smul,map_smul]
    rfl
  intro ε hε
  filter_upwards [he,hh ε hε] with s hs hh'
  simp only [act,Pi.add_apply,Pi.zero_apply,smul_zero,add_zero] at hh' ⊢
  rw [hs]
  have he' (D : Output s.2.1 →ₗ[ℝ] Output s.2.1) (u v : Field s.2.1 s.2.2) :
      D ∘ (a s • u+b s • v) = a s • (D ∘ u)+b s • (D ∘ v) := by
    funext ω; simp
  rwa [he']

end Gas.Warm
end Melting.Fine.Scalar

import Melting.Fine.Scalar.Identification

/-! The effective bilinear form may still depend on the box and time
step. For any two wave numbers we can use the same indices, and the
rotation average removes the direction before comparing them. -/
noncomputable section
open Orientation Filter Real
open scoped Topology Classical RealInnerProductSpace
namespace Melting.Fine.Scalar
variable {w β r L : ℝ}

abbrev Form := V →ₗ[ℝ] V →ₗ[ℝ] ℝ

def effective (h : Gas.Warm w β r L) (n m : ℕ) : Form :=
  LinearMap.mk₂ ℝ (fun x y => dot x y - uptake (h.tangent n m (faceVec n x)) y)
    (by
      intro x y z
      rw [map_add,map_add,uptake_add]
      simp [dot]; ring)
    (by
      intro c x y
      rw [map_smul,map_smul,uptake_smul]
      simp [dot]; ring)
    (by
      intro x y z
      rw [uptake,uptake,uptake,map_add,inner_add_right,add_div]
      simp [dot]; ring)
    (by
      intro c x y
      simp only [uptake,map_smul,real_inner_smul_right,smul_eq_mul,mul_div_assoc]
      simp [dot]; ring)

lemma value_effective (h : Gas.Warm w β r L) (k : V) (hk : k ≠ 0) (n m : ℕ) :
    value (effective h n m) (direction k) = h.inverseGain (k,n,m) := by
  have hh : avg (repeatFace ray (k,n,m)) = faceVec n (direction k) :=
    avg_const (I := Path n m) _
  change dot (direction k) (direction k) -
    uptake (h.tangent n m (faceVec n (direction k))) (direction k) = _
  rw [show dot (direction k) (direction k) = 1 from direction_unit hk,← hh]
  rfl

theorem averaged_error (h : Gas.Warm w β r L) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k in 𝓝[≠] (0 : V), ∀ᶠ n in atTop, ∀ᶠ m in atTop,
      |coefficient w β k * av (effective h n m) - 1| ≤ δ := by
  have hh := Metric.tendsto_nhds.mp h.coefficient_inverse δ hd
  rw [often] at hh
  have he : ∀ᶠ k in 𝓝[≠] (0 : V), ∀ᶠ n in atTop, ∀ᶠ m in atTop,
      |coefficient w β k * value (effective h n m) (direction k) - 1| ≤ δ := by
    filter_upwards [hh,self_mem_nhdsWithin] with k hs hk
    filter_upwards [hs] with n hn
    filter_upwards [hn] with m hm
    rw [value_effective h k hk,← Real.dist_eq]
    exact hm.le
  filter_upwards [self_mem_nhdsWithin,he,R_limit.eventually he,
    (R_limit.comp R_limit).eventually he] with k hk h₁ h₂ h₃
  filter_upwards [h₁,h₂,h₃] with n h₁ h₂ h₃
  filter_upwards [h₁,h₂,h₃] with m h₁ h₂ h₃
  simp only [Function.comp_apply,coefficient_R h.p.hw h.p.hb,direction_R,abs_le] at h₁ h₂ h₃
  have ha := congrArg (fun z => coefficient w β k * z)
    (orbit (effective h n m) (direction_unit hk))
  rw [abs_le]; constructor <;> linarith only [h₁,h₂,h₃,ha]

private lemma compare_two {x y a δ : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hd : δ ≤ 1/2) (h₁ : |x*a-1| ≤ δ) (h₂ : |y*a-1| ≤ δ) :
    |x-y| ≤ 4*δ := by
  have ht : 0 < a := pos_of_mul_pos_right (by linarith [(abs_le.mp h₁).1] : 0 < x*a) hx
  have ha : 1/2 ≤ a := by linarith [(abs_le.mp h₁).1,mul_le_mul_of_nonneg_right hx' ht.le]
  have he := mul_le_mul_of_nonneg_left ha (abs_nonneg (x-y))
  have hh : |x-y| * a ≤ 2*δ := by
    rw [← abs_of_pos ht,← abs_mul,sub_mul,abs_le]
    rw [abs_le] at h₁ h₂
    constructor <;> linarith
  linarith only [he,hh]

theorem vanishing (h : Gas.Warm w β r L) : VanishingOscillation w β := by
  apply vanish_of_local h.p.hw h.p.hb
  intro ε he
  let δ := min (1/2) (ε/4)
  have hd : 0 < δ := by unfold δ; positivity
  have hh := averaged_error h hd
  obtain ⟨k₀,h₀⟩ := hh.exists
  refine ⟨coefficient w β k₀,?_⟩
  filter_upwards [hh,self_mem_nhdsWithin] with k hs hk
  obtain ⟨n,hn,hn'⟩ := (hs.and h₀).exists
  obtain ⟨m,hm,hm'⟩ := (hn.and hn').exists
  obtain ⟨hl,hu⟩ := coefficient_bounds h.p.hw h.p.hb (k := k) hk
  exact (compare_two hl hu (min_le_left _ _) hm hm').trans
    (by linarith only [show δ ≤ ε/4 from min_le_right _ _])

end Melting.Fine.Scalar

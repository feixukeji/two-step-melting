import Melting.Fine.Scalar.White

/-! Polynomial approximation to the square root on the full interval
[0,1], including the null space. -/
noncomputable section
open Real Filter Finset
open scoped Classical RealInnerProductSpace Topology
namespace Melting.Fine.Scalar

def poly (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => poly x n + (1/2)*(x-poly x n*poly x n)

lemma poly_bound {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (n : ℕ) :
    0 ≤ poly x n ∧ poly x n ≤ √x ∧ √x-poly x n ≤ 2/(n+2:ℝ) := by
  have hs := sqrt_nonneg x
  have hs' : √x ≤ 1 := sqrt_le_one.mpr hu
  have he := sq_sqrt hx
  induction n with
  | zero => norm_num [poly]; exact hu
  | succ n ih =>
    obtain ⟨ha,hb,hc⟩ := ih
    rw [poly,Nat.cast_succ]
    refine ⟨by nlinarith,?_,?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr hb)
        (show 0 ≤ 2-√x-poly x n by linarith)]
    let b := 2/((n:ℝ)+2)
    have ht : b ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    have hi : b-b*b/2 ≤ 2/((n:ℝ)+1+2) := by
      unfold b; field_simp; nlinarith
    apply le_trans _ hi
    have hd := mul_nonneg (sub_nonneg.mpr (show √x-poly x n ≤ b from hc))
      (show 0 ≤ 2-b-(√x-poly x n) by linarith)
    nlinarith only [he,hd,mul_nonneg ha (sub_nonneg.mpr hb)]

namespace Frame
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P Q : QuadraticForm ℝ X} (A : Frame P Q E)

def approx : ℕ → E →ₗ[ℝ] E
  | 0 => 0
  | n+1 => approx n + (1/2:ℝ) • (A.T - (approx n).comp (approx n))

lemma approx_inner (n : ℕ) (i : idx E) (x : E) :
    ⟪A.eig i,A.approx n x⟫ = poly (A.val i) n * ⟪A.eig i,x⟫ := by
  induction n generalizing x with
  | zero => simp [approx,poly]
  | succ n ih =>
    simp only [approx,poly,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      LinearMap.comp_apply,inner_add_right,real_inner_smul_right,inner_sub_right,ih]
    rw [A.symm,A.at_eig,real_inner_smul_right,real_inner_comm x]
    ring

lemma norm_expansion (x : E) : ‖x‖^2 = ∑ i, ⟪A.eig i,x⟫^2 := by
  rw [← real_inner_self_eq_norm_sq,← A.eig.sum_inner_mul_inner x x]
  exact sum_congr rfl fun _ _ => by rw [real_inner_comm x,pow_two]

lemma approx_error (n : ℕ) (x : E) :
    ‖A.root x-A.approx n x‖ ≤ 2/(n+2:ℝ)*‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [A.norm_expansion,mul_pow,A.norm_expansion x,mul_sum]
  apply sum_le_sum
  intro i _
  rw [inner_sub_right,A.root_symm,A.root_eig,real_inner_smul_left,A.approx_inner,
    ← sub_mul,mul_pow]
  obtain ⟨_,hl,hu⟩ := poly_bound (A.val_nn i) (A.val_le i) n
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hl) hu 2) (sq_nonneg _)
end Frame

namespace Gas.Warm
variable {w β r L : ℝ} (h : Warm w β r L)

def approx (j : ℕ) : Ops := fixed fun n => (h.p.A n).approx j
def root : Ops := fixed fun n => (h.p.A n).root

lemma approx_reg (j : ℕ) {F : Family} (hF : RegularField F) :
    RegularField (act (h.approx j) F) := by
  induction j generalizing F with
  | zero =>
    have he : act (h.approx 0) F = 0 := by
      funext s ω
      change (h.p.A s.2.1).approx 0 (F s ω) = 0
      rw [Frame.approx,LinearMap.zero_apply]
    rw [he]; exact simple_zero.regular
  | succ j ih =>
    have he : act (h.approx (j+1)) F =
        act (h.approx j) F + (1/2:ℝ) •
          (act h.p.feedback F - act (h.approx j) (act (h.approx j) F)) := by
      funext s ω
      change (h.p.A s.2.1).approx (j+1) (F s ω) = _
      rw [Frame.approx]; rfl
    rw [he]
    exact (ih hF).add ((((h.propagate hF).reg).sub (ih (ih hF))).scale (1/2))

lemma root_reg {F : Family} (hF : RegularField F) : RegularField (act h.root F) := by
  obtain ⟨B,hb,hB⟩ := hF.bounded
  apply RegularField.closure
  intro ε he
  have ht : Tendsto (fun j : ℕ => 2/((j:ℝ)+2)*B) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ)) |>.div_atTop
      (tendsto_atTop_add_const_right _ (2:ℝ) tendsto_natCast_atTop_atTop)).mul_const B
  obtain ⟨j,hj⟩ := (ht.eventually_lt_const he).exists
  refine ⟨_,h.approx_reg j hF,?_⟩
  filter_upwards [hB] with s hs
  exact (rms_mono (Y := F s) (by positivity : (0:ℝ) ≤ 2/(j+2:ℝ))
    (fun ω => (h.p.A s.2.1).approx_error j (F s ω))).trans
    ((mul_le_mul_of_nonneg_left hs (by positivity)).trans hj.le)

def raw : Family := fun s => (h.p.N s.2.1).raw (mesh (s.2.2+1))
lemma raw_reg : RegularField h.raw := by
  have he : h.raw = act h.root iid := by
    funext s ω
    change mesh _ • (∑ j, (h.p.A s.2.1).root
      (white (EuclideanSpace.basisFun (Index s.2.1) ℝ) (ω j))) =
      (h.p.A s.2.1).root (coins _ _ ω)
    rw [coins_eq,map_smul,map_sum]
  rw [he]; exact h.root_reg iid_regular

end Gas.Warm
end Melting.Fine.Scalar

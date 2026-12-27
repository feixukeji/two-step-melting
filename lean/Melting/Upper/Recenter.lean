import Melting.Upper.Slope

/-! Simultaneous recentering. M represents t C C* in lattice coordinates.
The norm is the maximum over all components and all faces. -/
noncomputable section
open Orientation Real
open scoped NNReal
namespace Melting.Upper

variable {ι : Type} [Fintype ι] {κ K : ℝ} {n : ℕ}
  (hk : 1 ≤ κ) (hu : κ ≤ K)

def tiltArray (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (q : ι → CV) :=
  fun i => tilt hk hu (average n (q i))

def liftArray (x : ι → V) := fun i => liftR (x i)

lemma lift_norm (x y : ι → V) : ‖liftArray x - liftArray y‖ = ‖x-y‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    simp only [Pi.sub_apply,liftArray,← liftR_sub,norm_liftR]
    exact norm_le_pi_norm (x-y) i
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    simpa only [Pi.sub_apply,liftArray,← liftR_sub,norm_liftR] using
      norm_le_pi_norm (liftArray x - liftArray y) i

def InTube (n : ℕ) (K : ℝ) (q : ι → CV) :=
  ∀ i, ‖imaginary (average n (q i))‖ ≤ width K

structure SmallMap (M : (ι → CV) →L[ℂ] (ι → CV)) (K : ℝ) (n : ℕ) : Prop where
  width_ok : 2/(n:ℝ) ≤ width K
  pos : 0 < n
  real : ∀ x : ι → V, ∃ y, M (liftArray x) = liftArray y
  small : ∀ x, ‖M x‖ ≤ (n:ℝ) / (4*tiltCost K) * ‖x‖

variable {M : (ι → CV) →L[ℂ] (ι → CV)}

lemma SmallMap.half (H : SmallMap M K n) {q r : ι → CV}
    (hq : InTube n K q) (hr : InTube n K r) :
    ‖M (tiltArray hk hu n q) - M (tiltArray hk hu n r)‖ ≤ 1/2 * ‖q-r‖ := by
  have hn : (0:ℝ) < n := by exact_mod_cast H.pos
  have ht := tilt_pos K
  rw [← map_sub]
  apply (H.small _).trans
  have he : ‖tiltArray hk hu n q - tiltArray hk hu n r‖ ≤
      2*tiltCost K*((n:ℝ)⁻¹ * ‖q-r‖) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    apply (tilt_lipschitz hk hu (hq i) (hr i)).trans
    rw [average,average,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    gcongr
    exact norm_le_pi_norm (q-r) i
  apply (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ (n:ℝ)/(4*tiltCost K))).trans
  exact le_of_eq (by field_simp; ring)

omit [Fintype ι] in
lemma tube_real (x : ι → V) (n : ℕ) (K : ℝ) : InTube n K (liftArray x) := by
  intro i
  rw [avg_imag]
  simpa [imaginary,liftArray,liftR] using (width_pos K).le

lemma SmallMap.real_solution (H : SmallMap M K n) (a : ι → V) :
    ∃ q : ι → V, liftArray q = liftArray a - M (tiltArray hk hu n (liftArray q)) := by
  have hreal (x : ι → V) : ∃ y, M (tiltArray hk hu n (liftArray x)) = liftArray y := by
    have he : tiltArray hk hu n (liftArray x) =
        liftArray (fun i => inverseMean hk ((n:ℝ)⁻¹ • x i)) := by
      funext i
      have h1 : average n (liftArray x i) = liftR ((n:ℝ)⁻¹ • x i) := by
        ext <;> simp [average,liftR,liftArray,Complex.real_smul]
      rw [tiltArray,h1,tilt_real]
      rfl
    rw [he]
    exact H.real _
  choose f hf using hreal
  have hc : ContractingWith (1/2:ℝ≥0) (fun x => a - f x) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    rw [dist_eq_norm,dist_eq_norm,sub_sub_sub_cancel_left,← lift_norm,← hf,← hf,norm_sub_rev]
    push_cast
    rw [← lift_norm x y]
    exact H.half hk hu (tube_real _ _ _) (tube_real _ _ _)
  let q := ContractingWith.fixedPoint _ hc
  have hq : a - f q = q := hc.fixedPoint_isFixedPt
  refine ⟨q,?_⟩
  rw [hf,← show liftArray (a-f q) = liftArray a-liftArray (f q) by
    funext i; simp [liftArray],hq]

lemma SmallMap.tube_add (H : SmallMap M K n) (q : ι → V) {v : ι → CV} (hv : ‖v‖ ≤ 2) :
    InTube n K (liftArray q+v) := by
  intro i
  rw [avg_imag]
  apply le_trans _ H.width_ok
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := imaginary_le ((liftArray q+v) i) (q i)
  simp only [Pi.add_apply,liftArray,add_sub_cancel_left] at h
  exact h.trans ((norm_le_pi_norm v i).trans hv)

omit [Fintype ι] in
lemma tiltArray_holo {s : Set ℂ} (hs : IsOpen s) {f : ℂ → ι → CV}
    (hf : DifferentiableOn ℂ f s) (ht : ∀ z ∈ s, InTube n K (f z)) :
    DifferentiableOn ℂ (fun z => tiltArray hk hu n (f z)) s := by
  apply differentiableOn_pi.mpr
  intro i
  have hd := differentiableOn_pi.mp hf i
  have ha : DifferentiableOn ℂ (fun z => average n (f z i)) s := by unfold average; fun_prop
  exact (globalChart_holo hk hu hs ha fun z hz => (ht z hz i).trans_lt
    (by unfold width; linarith [chart_pos K])).fst

/-- Solve q = C Y - M h(q/n) on an analytic perturbation of any real CY.
This form suffices on the disk of radius 2 used for the angular shift. -/
theorem SmallMap.simultaneous (H : SmallMap M K n) (a : ι → V) {s : Set ℂ}
    (hs : IsOpen s) (b : ℂ → ι → CV) (hb : DifferentiableOn ℂ b s)
    (hb' : ∀ z ∈ s, ‖b z‖ ≤ 1) :
    ∃ (q₀ : ι → V) (q : ℂ → ι → CV), DifferentiableOn ℂ q s ∧
      liftArray q₀ = liftArray a - M (tiltArray hk hu n (liftArray q₀)) ∧
      ∀ z ∈ s, q z = liftArray a + b z - M (tiltArray hk hu n (q z)) ∧
        ‖q z-liftArray q₀‖ ≤ 2*‖b z‖ ∧ InTube n K (q z) := by
  obtain ⟨q₀,hq⟩ := H.real_solution hk hu a
  let T := fun v => M (tiltArray hk hu n (liftArray q₀ + v))
  let F := fun z v => b z - (T v - T 0)
  have hc (z : ℂ) (hz : z ∈ s) : Contracts 2 (F z) := by
    refine ⟨by norm_num,by simpa [F] using hb' z hz,?_⟩
    intro u v hu' hv
    have h := H.half hk hu (H.tube_add q₀ hu') (H.tube_add q₀ hv)
    unfold F T
    rw [sub_sub_sub_cancel_left,sub_sub_sub_cancel_right,norm_sub_rev]
    rwa [add_sub_add_left_eq_sub] at h
  classical
  let v := fun z => if h : z ∈ s then (hc z h).exists_solution.choose else 0
  have hv (z) (hz : z ∈ s) : ‖v z‖ ≤ 2 ∧ F z (v z) = v z := by
    unfold v
    rw [dite_eq_left hz]
    exact (hc z hz).exists_solution.choose_spec
  have hd : DifferentiableOn ℂ v s := by
    refine Contracts.holomorphic hs hc ?_ hv
    intro w hw hw'
    have ha := tiltArray_holo hk hu hs ((differentiableOn_const (liftArray q₀)).add hw)
      (fun z hz => H.tube_add q₀ (hw' z hz))
    exact hb.sub ((M.differentiable.comp_differentiableOn ha).sub (differentiableOn_const _))
  refine ⟨q₀,fun z => liftArray q₀ + v z,(differentiableOn_const _).add hd,hq,?_⟩
  intro z hz
  obtain ⟨hv1,hv2⟩ := hv z hz
  refine ⟨?_,?_,H.tube_add q₀ hv1⟩
  · have he : v z = b z - (M (tiltArray hk hu n (liftArray q₀ + v z)) -
        M (tiltArray hk hu n (liftArray q₀))) := by simpa [F,T] using hv2.symm
    calc
      _ = (liftArray a - M (tiltArray hk hu n (liftArray q₀))) +
          (b z - (M (tiltArray hk hu n (liftArray q₀ + v z)) -
            M (tiltArray hk hu n (liftArray q₀)))) := congrArg₂ (· + ·) hq he
      _ = _ := by abel
  · rw [add_sub_cancel_left]
    simpa [F] using (hc z hz).bound hv1 hv2

end Melting.Upper

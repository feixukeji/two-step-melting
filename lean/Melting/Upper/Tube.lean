import Melting.Upper.Cumulant
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Holomorphy along curves and the uniform bound for complex tilt perturbations. -/
noncomputable section
open Orientation Real
namespace Melting.Upper

variable {p : T → ℝ} {z : T} {m D : ℝ} {s : Set ℂ} {w : ℂ → CV}

lemma Envelope.mgf_holo (H : Envelope p z m D) (hs : IsOpen s)
    (hw : DifferentiableOn ℂ w s) (hb : ∀ u ∈ s, ‖w u‖ ≤ 1) :
    DifferentiableOn ℂ (fun u => mgf p (w u)) s := by
  let B := D + 2*massBound D
  have ht : (fun u => mgf p (w u)) =
      fun u => ∑' i, mgfTerm p (w u) (i+z) := by
    funext u
    exact ((Equiv.addRight z).tsum_eq (mgfTerm p (w u))).symm
  rw [ht]
  apply Complex.differentiableOn_tsum_of_summable_norm
    (F := fun i u => mgfTerm p (w u) (i+z)) (massBound_sum B).summable _ hs
  · intro i u hu
    rw [mgfTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (H.nonneg _),
      Complex.norm_exp]
    apply (mul_le_mul_of_nonneg_right (H.upper i) (exp_nonneg _)).trans
    rw [← exp_add,exp_le_exp]
    unfold B
    linarith only [taxi_pos i,(Complex.re_le_norm _).trans (H.kernel (hb u hu) i)]
  · intro i
    unfold mgfTerm pair
    fun_prop

variable {κ K R : ℝ} {n : ℕ}

lemma localEll_holo (hk : 1 ≤ κ) (hu : κ ≤ K) (g : V)
    (hs : IsOpen s) (hw : DifferentiableOn ℂ w s)
    (hb : ∀ u ∈ s, ‖w u-liftR g‖ ≤ 1)
    (hc : ∀ u ∈ s, momentBound (tailConst K)*‖w u-liftR g‖^2 ≤ 1/2) :
    DifferentiableOn ℂ (fun u => localEll κ g (w u)) s := by
  have H := law_envelope hk hu g
  have h := H.mgf_holo hs (hw.sub (differentiableOn_const (c := liftR g))) hb
  apply DifferentiableOn.add _ (h.clog ?_)
  · unfold pair
    fun_prop
  · intro u hu'
    apply Complex.mem_slitPlane_iff.mpr
    left
    have hr := (abs_le.mp ((Complex.abs_re_le_norm _).trans
      ((H.mgf_quad (hb u hu')).trans (hc u hu')))).1
    rw [Complex.sub_re,Complex.one_re] at hr
    change 0 < (mgf (law κ g) (w u - liftR g)).re
    linarith

lemma proj_dist (h : CV) (g : V) : ‖proj h - liftR g‖ ≤ ‖h-liftR g‖ := by
  have aux (v : ℂ) (x : ℝ) : ‖(v.re:ℂ) - x‖ ≤ ‖v - (x:ℂ)‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simpa only [Complex.sub_re,Complex.ofReal_re] using Complex.abs_re_le_norm (v - x)
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,proj,liftR,realPart]
  exact max_le_max (aux _ _) (aux _ _)

def tubeScale (K R : ℝ) := 1 + R + 2 * momentBound (tailConst K) * R^2
def tubeBudget (K R : ℝ) :=
  limitConst K + tubeScale K R + |log (ampMin K)|

private lemma data (hR : 0 ≤ R) (hn : tubeScale K R ≤ (n:ℝ)) :
    1 ≤ (n:ℝ) ∧ R/n ≤ 1 ∧ momentBound (tailConst K)*(R/n)^2 ≤ 1/2 ∧
    R ≤ tubeBudget K R ∧ limitConst K ≤ tubeBudget K R ∧
    2 * momentBound (tailConst K) * R^2 ≤ tubeBudget K R := by
  have hM : 0 < momentBound (tailConst K) := massBound_pos _
  unfold tubeBudget tubeScale at *
  have he : 0 ≤ 2 * momentBound (tailConst K) * R^2 := by positivity
  have hl := limitConst_pos K
  have ha := abs_nonneg (log (ampMin K))
  have h1 : 1 ≤ (n:ℝ) := by linarith
  have hp : (0:ℝ) < n := by linarith
  refine ⟨h1,(div_le_one hp).mpr (by linarith),?_,by linarith,by linarith,by linarith⟩
  rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- Uniform tilt-tube bound. The analytic inverse need only land within R/n
of its real value. The log amplitude may be any perturbation of size R/n.
Both cumulant remainders and the far tail are controlled here. -/
theorem tube_limit (hk : 1 ≤ κ) (hu : κ ≤ K) (hR : 0 ≤ R)
    (hn : tubeScale K R ≤ (n:ℝ)) (g : V) {h : CV} {A : CV → ℂ}
    (hd : ‖h-liftR g‖ ≤ R/n)
    (hA : A (liftR g) = (log (amp κ g):ℂ)) (ha : ‖A h - A (liftR g)‖ ≤ R/n) (b : T) :
    ‖ratio n (W κ n b) (vec b) (localEll κ g) A h - 1‖ ≤
      tubeConst (tubeBudget K R) / n * (1 + ‖vec b - (n:ℝ) • mean κ g‖^2) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := data hR hn
  have hp : (0:ℝ) < n := by linarith
  have hM : 0 < momentBound (tailConst K) := massBound_pos _
  have aux (x : CV) (hx : ‖x-liftR g‖ ≤ R/n) :
      ‖remLog n (localEll κ g) ((n:ℝ) • mean κ g) (liftR g) x‖ ≤ tubeBudget K R / n := by
    have hs := pow_le_pow_left₀ (norm_nonneg _) hx 2
    apply (remLog_quad hk hu g n (hx.trans h2)
      ((mul_le_mul_of_nonneg_left hs hM.le).trans h3)).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
      (show 0 ≤ 2*momentBound (tailConst K) by positivity)) hp.le).trans
    rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) hp]
    linarith only [mul_le_mul_of_nonneg_right h6 (sq_nonneg (n:ℝ))]
  have hd' := div_le_div_of_nonneg_right h4 hp.le
  refine complex_uniform hk hu (by exact_mod_cast hp) h5 rfl (localEll_real hk g) hA
    (hd.trans hd') (ha.trans hd') ?_ (aux h hd) (aux _ ((proj_dist h g).trans hd)) b
  have hr := (abs_le.mp ((Complex.abs_re_le_norm _).trans (ha.trans h2))).1
  rw [Complex.sub_re,hA,Complex.ofReal_re] at hr
  have hl := log_le_log (ampMin_pos _) (amp_lower hk hu g)
  unfold tubeBudget tubeScale
  linarith only [hr,hl,neg_le_abs (log (ampMin K)),limitConst_pos K,hR,
    show 0 ≤ 2*momentBound (tailConst K)*R^2 by positivity]

/-- The bound and holomorphy used on one complex shift. No growth
condition on the real part of the base point g is required. -/
theorem curve_limit (hk : 1 ≤ κ) (hu : κ ≤ K) (hR : 0 ≤ R)
    (hn : tubeScale K R ≤ (n:ℝ)) (g : V) (A : CV → ℂ)
    (hA : A (liftR g) = (log (amp κ g):ℂ))
    (hs : IsOpen s) (hw : DifferentiableOn ℂ w s)
    (hd : ∀ u ∈ s, ‖w u-liftR g‖ ≤ R/n)
    (hc : DifferentiableOn ℂ (fun u => A (w u)) s)
    (ha : ∀ u ∈ s, ‖A (w u)-A (liftR g)‖ ≤ R/n) (b : T) :
    let f := fun u => ratio n (W κ n b) (vec b) (localEll κ g) A (w u) - 1
    DifferentiableOn ℂ f s ∧ ∀ u ∈ s, ‖f u‖ ≤
      tubeConst (tubeBudget K R) / n * (1 + ‖vec b - (n:ℝ) • mean κ g‖^2) := by
  intro f
  refine ⟨?_,fun u h => tube_limit hk hu hR hn g (hd u h) hA (ha u h) b⟩
  obtain ⟨_,h2,h3,_⟩ := data hR hn
  have hM : 0 < momentBound (tailConst K) := massBound_pos _
  have hl := localEll_holo hk hu g hs hw (fun u h => (hd u h).trans h2) (fun u h =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hd u h) 2) hM.le).trans h3)
  have hp : DifferentiableOn ℂ (fun u => pair (w u) (vec b)) s := by
    unfold pair
    fun_prop
  unfold f ratio tilted
  refine DifferentiableOn.sub (DifferentiableOn.mul
    (DifferentiableOn.mul (differentiableOn_const _) (DifferentiableOn.mul
      (differentiableOn_const _) ?_)) ?_) (differentiableOn_const _)
  · apply DifferentiableOn.cexp
    exact hp.sub (DifferentiableOn.mul (differentiableOn_const _) hl)
  · apply DifferentiableOn.cexp
    exact hc.neg

end Melting.Upper

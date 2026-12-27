import Melting.Upper.Amplitude

/-! Identification of the real slice of the complex saddle and amplitude. -/
noncomputable section
open Orientation Real MeasureTheory
namespace Melting.Upper

variable {p : T → ℝ} {z : T} {m D κ K : ℝ}

@[simp] lemma liftR_add (x y : V) : liftR (x+y) = liftR x + liftR y := by
  ext <;> simp [liftR]
@[simp] lemma liftR_sub (x y : V) : liftR (x-y) = liftR x - liftR y := by
  ext <;> simp [liftR]
@[simp] lemma liftR_zero : liftR 0 = 0 := by simp [liftR]

lemma liftR_inj : Function.Injective liftR := by
  intro x y h
  simpa [realPart,liftR] using congrArg realPart h

lemma Envelope.solve_real (H : Envelope p z m D) (x : V)
    (hd : ‖liftR x‖ ≤ targetRadius m D) :
    ∃ v, H.solve (liftR x) = liftR v := by
  let u := H.solve (liftR x)
  have hu : ‖u‖ ≤ newtonRadius m D := (H.solution hd).1
  have hc : ‖star u‖ ≤ newtonRadius m D := by simpa [Prod.norm_def] using hu
  have hs : HasSum (fun i => mgfTerm p (star u) i •
      (liftR (disp (bary p) i) - liftR x)) 0 := by
    have hh := (H.saddle hd).star
    rw [star_zero] at hh
    refine hh.congr_fun fun i => ?_
    change mgfTerm p (star u) i • _ = star (mgfTerm p u i • _)
    ext <;> simp [mgfTerm,pair,liftR,← Complex.exp_conj]
  have hsum := H.saddle_sum (hd.trans (min_le_left _ _)) (hc.trans (min_le_left _ _))
  have he := (H.solved_iff (liftR x) (star u)).mpr (sub_eq_zero.mp (hsum.unique hs))
  have hh : star u = u := (H.contraction hd).unique hc hu he (H.solution hd).2
  have h₁ := congrArg (fun w : CV => w.1.im) hh
  have h₂ := congrArg (fun w : CV => w.2.im) hh
  simp only [Prod.fst_star,Prod.snd_star,Complex.star_def,Complex.conj_im] at h₁ h₂
  refine ⟨realPart u,?_⟩
  change u = liftR (realPart u)
  exact Prod.ext (Complex.ext rfl (show u.1.im = 0 by linarith))
    (Complex.ext rfl (show u.2.im = 0 by linarith))

lemma mgf_real (hk : 1 ≤ κ) (g v : V) :
    ∃ t : ℂ, t ≠ 0 ∧ mgf (law κ g) (liftR v) = t ∧
      ∀ i, mgfTerm (law κ g) (liftR v) i = t * (law κ (g+v) i:ℂ) := by
  let t := (exp (ell κ (g+v) - ell κ g - dot v (mean κ g)):ℂ)
  have he (i : T) : mgfTerm (law κ g) (liftR v) i = t * (law κ (g+v) i:ℂ) := by
    rw [mgfTerm,exp_tilt hk g i,exp_tilt hk (g+v) i]
    change _ * Complex.exp (pair _ (vec i-mean κ g)) = _
    unfold t
    rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_exp,
      Complex.ofReal_exp,mul_assoc,mul_left_comm (Complex.exp _),← Complex.exp_add,
      ← Complex.exp_add]
    congr 2
    simp [dot,pair,liftR]
    ring
  refine ⟨t,by unfold t; simp,?_,he⟩
  rw [mgf]
  simp_rw [he]
  rw [tsum_mul_left,← Complex.ofReal_tsum,(law_envelope hk le_rfl (g+v)).total.tsum_eq]
  simp

lemma saddle_mean (hk : 1 ≤ κ) (g v x : V)
    (hs : HasSum (fun i => mgfTerm (law κ g) (liftR v) i •
      (liftR (disp (mean κ g) i) - liftR x)) 0) :
    mean κ (g+v) = mean κ g + x := by
  obtain ⟨t,ht,_,he⟩ := mgf_real hk g v
  have H := law_envelope hk le_rfl (g+v)
  let y := liftR (mean κ (g+v) - (mean κ g + x))
  have hy := (H.centered_lift.add ((Complex.hasSum_ofReal.mpr H.total).smul_const y)).const_smul t
  rw [Complex.ofReal_one,one_smul,zero_add] at hy
  have ht' : t • y = 0 := by
    apply HasSum.unique _ hs
    refine hy.congr_fun fun i => ?_
    rw [he,mul_smul,← smul_add]
    congr 2
    change liftR (vec i - mean κ g) - liftR x =
      liftR (vec i - mean κ (g+v)) + liftR (mean κ (g+v) - (mean κ g+x))
    simp only [liftR_add,liftR_sub]
    abel
  have hz := (smul_eq_zero.mp ht').resolve_left ht
  exact sub_eq_zero.mp (liftR_inj (hz.trans liftR_zero.symm))

lemma ampC_real (hk : 1 ≤ κ) (g v x : V)
    (hm : mean κ (g+v) = mean κ g + x) :
    ampC (law κ g) (liftR x) (liftR v) = (amp κ (g+v):ℂ) := by
  obtain ⟨t,ht,hg,he⟩ := mgf_real hk g v
  have h (k : V) : varC (law κ g) (liftR x) (liftR v) k =
      (halfVar (law κ (g+v)) (disp (mean κ (g+v))) k:ℂ) := by
    rw [varC,hg,div_eq_iff ht,varNum,halfVar,Complex.ofReal_tsum,← tsum_mul_right]
    apply tsum_congr
    intro i
    rw [varTerm,he,hm]
    change _ * (((dot k (vec i-mean κ g)):ℂ) - pair (liftR x) k)^2 / 2 = _
    simp [disp,dot,pair,liftR]
    ring
  have heq (k : V) : kernelC (law κ g) (liftR x) (liftR v) k =
      (leading (halfVar (law κ (g+v)) (disp (mean κ (g+v)))) k:ℂ) := by
    rw [kernelC,h,leading,Complex.ofReal_exp,Complex.ofReal_neg]
  unfold ampC amp prefactor
  simp_rw [heq]
  rw [integral_complex_ofReal]
  push_cast
  rfl

end Melting.Upper

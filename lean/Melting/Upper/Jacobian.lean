import Melting.Upper.Tube

/-! Invertibility and a uniform inverse bound for the complexified
covariance. The two independent nearest neighbors control both components. -/
noncomputable section
open Orientation Real
namespace Melting.Upper

@[simp] lemma norm_liftR (v : V) : ‖liftR v‖ = ‖v‖ := by simp [liftR,Prod.norm_def]

def jacTerm (p : T → ℝ) (w : CV) (i : T) : CV :=
  ((p i:ℂ) * pair w (disp (bary p) i)) • liftR (disp (bary p) i)
def jac (p : T → ℝ) (w : CV) := ∑' i, jacTerm p w i

variable {p : T → ℝ} {z : T} {m D : ℝ}

lemma Envelope.jac_sum (H : Envelope p z m D) (w : CV) :
    HasSum (jacTerm p w) (jac p w) := by
  obtain ⟨_,_,hs⟩ := H.centered.moment 2 le_rfl (by decide)
  apply Summable.hasSum
  apply (hs.mul_left ‖w‖).summable.of_norm_bounded
  intro i
  rw [jacTerm,norm_smul,norm_mul,norm_liftR,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (H.nonneg i)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pair_bound _ _)
    (H.nonneg _)) (norm_nonneg _)).trans
  linarith only [show 0 ≤ ‖w‖ * p i * ‖disp (bary p) i‖^2 from
    mul_nonneg (mul_nonneg (norm_nonneg _) (H.nonneg i)) (sq_nonneg _)]

def Envelope.jacMap (H : Envelope p z m D) : CV →ₗ[ℂ] CV where
  toFun := jac p
  map_add' x y := by
    apply HasSum.tsum_eq
    refine ((H.jac_sum x).add (H.jac_sum y)).congr_fun fun i => ?_
    simp only [jacTerm,pair,Prod.fst_add,Prod.snd_add,← add_smul]
    congr 1
    ring
  map_smul' a x := by
    apply HasSum.tsum_eq
    refine ((H.jac_sum x).const_smul a).congr_fun fun i => ?_
    simp only [jacTerm,pair,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_smul]
    congr 1
    ring

lemma Envelope.jac_atom (H : Envelope p z m D) (w : CV) (i : T) (hi : m ≤ p i) :
    m*‖pair w (disp (bary p) i)‖^2 ≤ 2 * ‖jac p w‖ * ‖w‖ := by
  let f := fun i => p i * ‖pair w (disp (bary p) i)‖^2
  let L := fun x : CV => x.1 * star w.1 + x.2 * star w.2
  have hs := H.jac_sum w
  have h₁ := (hs.mapL (ContinuousLinearMap.fst ℂ ℂ ℂ)).mul_right (star w.1)
  have h₂ := (hs.mapL (ContinuousLinearMap.snd ℂ ℂ ℂ)).mul_right (star w.2)
  have hh : HasSum f (L (jac p w)).re := by
    refine (Complex.hasSum_re (h₁.add h₂)).congr_fun fun j => ?_
    simp [f,jacTerm,pair,liftR,Complex.sq_norm,Complex.normSq_apply]
    ring
  have hle := hh.summable.le_tsum i fun j _ => mul_nonneg (H.nonneg j) (sq_nonneg _)
  rw [hh.tsum_eq] at hle
  apply ((mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans hle).trans
  apply (Complex.re_le_norm _).trans
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_star,norm_star,two_mul,add_mul]
  exact add_le_add
    (mul_le_mul (norm_fst_le _) (norm_fst_le _) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le _) (norm_snd_le _) (norm_nonneg _) (norm_nonneg _))

lemma Envelope.jac_lower (H : Envelope p z m D) (w : CV) :
    m * ‖w‖ ≤ 8 * ‖jac p w‖ := by
  obtain ⟨h₀,h₁,h₂⟩ := H.atoms
  have he : ∃ i, m ≤ p i ∧
      ‖w‖ = ‖pair w (disp (bary p) i) - pair w (disp (bary p) z)‖ := by
    rw [Prod.norm_def]
    rcases le_total ‖w.1‖ ‖w.2‖ with hx|hx
    · refine ⟨b+z,h₂,?_⟩
      rw [max_eq_right hx]
      congr 1
      simp [pair,vec,disp,b]
      ring
    · refine ⟨a+z,h₁,?_⟩
      rw [max_eq_left hx]
      congr 1
      simp [pair,vec,disp,a]
      ring
  obtain ⟨i,hi,he⟩ := he
  by_cases hw : w = 0
  · rw [hw,norm_zero,mul_zero]; positivity
  have h := pow_le_pow_left₀ (norm_nonneg _) (he.le.trans (norm_sub_le _ _)) 2
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hw)
  linarith only [H.jac_atom w i hi,H.jac_atom w z h₀,
    mul_le_mul_of_nonneg_left h H.pos.le,
    mul_nonneg H.pos.le (sq_nonneg
      (‖pair w (disp (bary p) i)‖ - ‖pair w (disp (bary p) z)‖))]

def Envelope.equiv (H : Envelope p z m D) : CV ≃L[ℂ] CV := by
  have hi : Function.Injective H.jacMap := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro w hw
    have h := H.jac_lower w
    change jac p w = 0 at hw
    rw [hw,norm_zero,mul_zero] at h
    by_contra hn
    exact (mul_pos H.pos (norm_pos_iff.mpr hn)).not_ge h
  exact (LinearEquiv.ofBijective H.jacMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv

lemma Envelope.inverse_bound (H : Envelope p z m D) (x : CV) :
    ‖H.equiv.symm x‖ ≤ (8/m)*‖x‖ := by
  rw [div_mul_eq_mul_div,le_div_iff₀ H.pos,mul_comm _ m]
  have h := H.jac_lower (H.equiv.symm x)
  change _ ≤ 8*‖H.equiv (H.equiv.symm x)‖ at h
  rwa [H.equiv.apply_symm_apply] at h

end Melting.Upper

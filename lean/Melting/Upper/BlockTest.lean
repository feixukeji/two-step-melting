import Melting.Upper.BlockMeasure

/-! Comparison with any linear section whose realizations have the
specified character. The section may be many-to-one. -/
noncomputable section
open Orientation Real MeasureTheory Finset
namespace Melting.Upper.Block
variable {Λ Δ : Region} {n : ℕ} {K γ β : ℝ}
set_option maxHeartbeats 650000

lemma original_continuous (Λ : Region) (K β : ℝ) : Continuous (original Λ K β) := by
  have hp (e : Edge) : Continuous (elasticSq.longitudinal Λ e) :=
    (elasticSq.longitudinal Λ e).continuous_of_finiteDimensional
  have hq (f : Face) := (curlRow Λ f).continuous_of_finiteDimensional
  change Continuous (fun x => original Λ K β x)
  simp_rw [original_eval,elastic_eval,curl_eval]
  refine Continuous.add (continuous_const.mul (continuous_finsetSum _ ?_))
    (continuous_const.mul (continuous_finsetSum _ ?_))
  · exact fun e _ => (hp e).pow 2
  · intro f _
    change Continuous (fun x => Orientation.sq (curlRow Λ f x))
    unfold Orientation.sq dot
    fun_prop

lemma row_eq (F : Plane Λ →ₗ[ℝ] ℝ) (x : Sample Λ) :
    (encoding₀ Λ).row F x = F (bondsAt Λ x,0) := by
  change F ((encoding₀ Λ).val x) = _
  have he : (encoding₀ Λ).val x = (bondsAt Λ x,0) := by
    refine Prod.ext rfl ?_
    funext i
    change ((0:ℤ):ℝ) = 0
    simp
  rw [he]

lemma block_test (hk : 0 < K) (hb : 0 < β) (hg : 0 < γ)
    (E : Data Δ n →ₗ[ℝ] BondArray Λ)
    (he : ∀ X, original Λ K β (E X) ≤ raised Δ n K γ X)
    (ha : ∀ p, ∃ x, bondsAt Λ x = E (coordinates Δ n p))
    (F : Plane Λ →ₗ[ℝ] ℝ) (f : Sample Δ → ℝ)
    (hf : ∀ p, cos (F (E (coordinates Δ n p),0)) = f p.1) :
    Melting.mean (reference Λ) (H₀ K β) ((encoding₀ Λ).row F) ≤
      (∫ p, Gaussian.density (1+K) (n+1) γ p * f p ∂reference Δ) /
        ∫ p, Gaussian.density (1+K) (n+1) γ p ∂reference Δ := by
  let Z := ∫ x : Sample Λ, Melting.gauss (H₀ K β) x ∂reference Λ
  let Y := ∫ x : Sample Λ, Melting.gauss (H₀ K β) x * cos ((encoding₀ Λ).row F x) ∂reference Λ
  let T := coordinates Δ n
  let A := E.toAddMonoidHom.comp T
  let P := original Λ K β
  let Q := raised Δ n K γ
  let Φ := fun X => Z*(exp (-P X)*cos (F (X,0))) - Y*exp (-P X)
  let w := Melting.gauss (H (Λ := Δ) (n := n) K γ)
  let g := fun p : Points Δ n => Z*(w p * f p.1) - Y*w p
  have hT := readable Δ n
  have hφ : Continuous Φ := by
    have hp : Continuous P := original_continuous _ _ _
    have hh := F.continuous_of_finiteDimensional
    unfold Φ
    fun_prop
  have hq := original_law Λ hk hb
  have h₀ := (encoding₀ Λ).character F
  have hc := Restrict.centered_test (reference_law Λ) hq h₀
  have hΦ (x : Sample Λ) : centered (reference Λ) (H₀ K β) ((encoding₀ Λ).row F) x =
      Φ (bondsAt Λ x) := by
    rw [centered,wave,row_eq]; rfl
  have hq' := law Δ n hk hg
  have hm : Measurable w := hq'.meas.neg.exp
  have hfi (p : Points Δ n) : f p.1 = cos ((F.comp ((LinearMap.inl ℝ _ _).comp E)) (T p)) :=
    (hf p).symm
  have hm' : Measurable (fun p : Points Δ n => f p.1) := by
    simp_rw [hfi]
    exact (hT.2 _).cos
  have hi : Integrable (fun p => w p*f p.1) (refD Δ n) := by
    refine hq'.integrable.norm.mono' (hm.mul hm').aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul,Real.norm_eq_abs (f _),hfi]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)
  have hn : 0 ≤ ∫ p, g p ∂refD Δ n := by
    refine hc.subgroup (reference_law Λ) (bonds_readable Λ) hφ hΦ A ha T hT
      (Q - P.comp E) (fun x => sub_nonneg.mpr (he x)) (data Δ n hk hg) ?_
      ((measurable_const.mul (hm.mul hm')).sub (measurable_const.mul hm))
      ((hi.const_mul Z).sub (hq'.integrable.const_mul Y)) ?_ ?_
    · intro p
      change Z*(exp (-Q (T p))*f p.1)-Y*exp (-Q (T p)) =
        (Z*(exp (-P (E (T p)))*cos (F (E (T p),0)))-Y*exp (-P (E (T p)))) *
          exp (-(Q (T p)-P (E (T p))))
      rw [hf,show exp (-Q (T p)) = exp (-P (E (T p))) * exp (-(Q (T p)-P (E (T p)))) by
        rw [← exp_add]; congr 1; ring]
      ring
    · intro u h p
      have hw : w (u+p) = w p := by unfold w Melting.gauss; rw [hq'.gauge u h]
      have ht : T (u+p) = T p := by rw [map_add,show T u = 0 from hT.1 u h,zero_add]
      simp only [g,hw,hfi,ht]
    · intro p
      have hw : w (-p) = w p := by simp [w,Melting.gauss,H]
      simp only [g,hw,hfi,map_neg,cos_neg]
  have hw : Integrable w (refD Δ n) := hq'.integrable
  have hm₀ := integrate_block (Λ := Δ) hk γ n (fun _ => 1)
    (by simpa [w] using hw)
  simp only [mul_one] at hm₀
  unfold g at hn
  rw [integral_sub (hi.const_mul Z) (hw.const_mul Y),integral_const_mul,
    integral_const_mul,show w = Melting.gauss (H K γ) from rfl,hm₀,integrate_block hk γ n f hi] at hn
  have hZ : 0 < Z := gauss_pos hq
  have hd := Gaussian.density_mass Δ (by linarith : 1 ≤ 1+K) (Nat.succ_pos n) hg
  change Y/Z ≤ _
  rw [div_le_div_iff₀ hZ hd]
  apply le_of_mul_le_mul_left _ (scale_pos Δ n hk)
  linarith only [hn]

end Melting.Upper.Block

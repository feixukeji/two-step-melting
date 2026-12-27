import Melting.Upper.Noise
import Melting.PathLower

/-! Normalization and domination of the coarse weight with the actual
convolution factors. -/
noncomputable section
open Orientation MeasureTheory Real Finset
namespace Melting.Upper

lemma conv_nonneg {p : T → ℝ} (hp : ∀ i, 0 ≤ p i) (n : ℕ) (b : T) :
    0 ≤ conv p n b := by
  induction n generalizing b with
  | zero => simp [conv]; split <;> norm_num
  | succ n ih =>
    rw [conv]
    exact tsum_nonneg fun i => mul_nonneg (hp i) (ih _)

lemma conv_pos {p : T → ℝ} (hp : ∀ i, 0 < p i) (hs : HasSum p 1)
    {n : ℕ} (hn : 0 < n) (b : T) : 0 < conv p n b := by
  have hp' (i) := (hp i).le
  have h (n : ℕ) (b : T) : p b * conv p n 0 ≤ conv p (n+1) b := by
    rw [conv]
    have ht : Summable (fun i => p i * conv p n (b-i)) := by
      apply Summable.of_nonneg_of_le (fun i => mul_nonneg (hp' i) (conv_nonneg hp' _ _))
        _ hs.summable
      intro i
      exact mul_le_of_le_one_right (hp' i) ((le_abs_self _).trans (conv_le hp' hs _ _))
    simpa using ht.le_tsum b fun j _ => mul_nonneg (hp' _) (conv_nonneg hp' _ _)
  have hh (n : ℕ) : 0 < conv p n 0 := by
    induction n with
    | zero => simp [conv]
    | succ k ih => exact (mul_pos (hp 0) ih).trans_le (h k 0)
  cases n
  · contradiction
  · exact (mul_pos (hp _) (hh _)).trans_le (h _ _)

namespace Gaussian
variable {Λ : Region} {κ β : ℝ} {n : ℕ}

def field (p : Sample Λ) : BondArray Λ := fun e => edgeValue (fill Λ 0 p) e
def facesWeight (κ : ℝ) (n : ℕ) (p : Sample Λ) :=
  ∏ f ∈ faces Λ, W κ n (q (fill Λ 0 p) f)
def density (κ : ℝ) (n : ℕ) (β : ℝ) (p : Sample Λ) :=
  exp (-(β/2)*cost (field p)) * facesWeight κ n p

lemma field_eq (p : Sample Λ) : embed (field p) = sampleB p := by
  funext e
  by_cases h : e ∈ edges Λ
  · simp [field,embed,h,cart_edge,sampleB]
  · simp [sampleB,inactive_B p e h,embed,h]

lemma field_measurable (Λ : Region) : Measurable (field (Λ := Λ)) := by
  apply measurable_from_prod_countable_right
  intro i
  apply Continuous.measurable
  apply continuous_pi
  intro e
  have hv (x : T) : Continuous (fun z : Disp Λ => (fill Λ 0 (i,z)).1 x) := by
    by_cases h : x ∈ Λ <;> simp only [fill,h,↓reduceDIte] <;> fun_prop
  exact (((hv _).sub (hv _)).sub (continuous_const (y := vec ((fill Λ 0 (i,0)).2 e))))

lemma faces_measurable (Λ : Region) (κ : ℝ) (n : ℕ) :
    Measurable (facesWeight (Λ := Λ) κ n) :=
  measurable_from_prod_countable_right fun i =>
    measurable_const (a := facesWeight κ n (i,(0:Disp Λ)))

lemma faces_nonneg (hk : 1 ≤ κ) (n : ℕ) (p : Sample Λ) : 0 ≤ facesWeight κ n p :=
  prod_nonneg fun _ _ => conv_nonneg (fun i => (law_pos hk 0 i).le) _ _

lemma faces_le (hk : 1 ≤ κ) (n : ℕ) (p : Sample Λ) : facesWeight κ n p ≤ 1 := by
  have h := law_envelope hk le_rfl 0
  exact prod_le_one₀ (fun _ _ => conv_nonneg h.nonneg _ _)
    (fun _ _ => (le_abs_self _).trans (conv_le h.nonneg h.total _ _))

lemma density_pos (hk : 1 ≤ κ) (hn : 0 < n) (β : ℝ) (p : Sample Λ) : 0 < density κ n β p :=
  mul_pos (exp_pos _) (prod_pos fun _ _ =>
    conv_pos (law_pos hk _) (law_envelope hk le_rfl 0).total hn _)

lemma density_measurable (Λ : Region) (κ β : ℝ) (n : ℕ) :
    Measurable (density (Λ := Λ) κ n β) :=
  (measurable_const.mul (continuous_cost.measurable.comp (field_measurable Λ))).exp.mul
    (faces_measurable _ _ _)

theorem density_integrable (Λ : Region) (hk : 1 ≤ κ) (n : ℕ) (hb : 0 < β) :
    Integrable (density κ n β) (reference Λ) := by
  have hw : (0:ℝ) < 1/2 := by norm_num
  refine (integrable_density Λ 0 0 0 (admissible_quadratic hw) hb).mono'
    (density_measurable _ _ _ _).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  rw [density,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (exp_nonneg _) (faces_nonneg hk _ _)),
    density_zero hw hb,elastic_norm Λ hw hb]
  apply (mul_le_of_le_one_right (exp_nonneg _) (faces_le hk _ _)).trans
  rw [cost,field_eq,quad]
  exact le_of_eq (by ring_nf)

theorem density_mass (Λ : Region) (hk : 1 ≤ κ) (hn : 0 < n) (hb : 0 < β) :
    0 < ∫ p, density κ n β p ∂reference Λ := by
  apply (integral_pos_iff_support_of_nonneg (fun p => (density_pos hk hn β p).le)
    (density_integrable Λ hk n hb)).mpr
  apply lt_of_lt_of_le (b := reference Λ ({(0:Slip Λ)} ×ˢ Set.univ))
  · simp [slice_mass]
  exact measure_mono fun p _ => (density_pos hk hn β p).ne'

lemma coarse_eq (L m : ℕ) (γ K : ℝ) :
    coarseWeight L m γ K = density (1+K) (L^2) γ := by
  funext p
  have h (f : Face) : Orientation.sq (curl (sampleB p) f) =
      Orientation.sq (lat (q (fill (hex m) 0 p) f)) := by simp [sampleB,curl_B,Orientation.sq,dot]
  simp only [density,cost,field_eq,quad,h]
  rfl

end Gaussian
end Melting.Upper

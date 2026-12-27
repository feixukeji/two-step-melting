import Melting.Upper.Fourier

/-! The Fourier hypotheses follow from centered moments of orders two through four
and two adjacent pairs of atoms. No compactness argument for the spectral gap. -/
noncomputable section
open Orientation Real
namespace Melting.Upper

def char (p : T → ℝ) (X : T → V) (k : V) :=
  ∑' i, (p i : ℂ) * phase (dot k (X i))
def halfVar (p : T → ℝ) (X : T → V) (k : V) :=
  ∑' i, p i * (dot k (X i))^2 / 2

structure Centered (p : T → ℝ) (X : T → V) (m M : ℝ) : Prop where
  pos : 0 < m
  mpos : 0 ≤ M
  nonneg : ∀ i, 0 ≤ p i
  total : HasSum p 1
  mean : ∀ k, HasSum (fun i => p i * dot k (X i)) 0
  moment : ∀ j : ℕ, 2 ≤ j → j ≤ 4 →
    ∃ A ≤ M, HasSum (fun i => p i * (2*‖X i‖)^j) A
  atoms : ∀ k : V, ∃ i j, i ≠ j ∧ m ≤ p i ∧ m ≤ p j ∧
    |dot k (X i) - dot k (X j)| = ‖k‖

lemma phase_re (x : ℝ) : (phase x).re = cos x := by simp [phase,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]
lemma phase_im (x : ℝ) : (phase x).im = sin x := by simp [phase,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]
lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

variable {p : T → ℝ} {X : T → V} {m M : ℝ}

lemma Centered.char_sum (H : Centered p X m M) (k : V) :
    HasSum (fun i => (p i:ℂ) * phase (dot k (X i))) (char p X k) := by
  apply Summable.hasSum
  exact H.total.summable.of_norm_bounded fun i => by
    rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (H.nonneg i)]

lemma Centered.cont (H : Centered p X m M) : Continuous (char p X) := by
  apply continuous_tsum (f := fun i k => (p i:ℂ)*phase (dot k (X i)))
    (by intro i; unfold phase dot; fun_prop) H.total.summable
  intro i k
  rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (H.nonneg i)]

lemma Centered.moment_dot (H : Centered p X m M) (k : V) (j : ℕ) (h : 2 ≤ j) (h' : j ≤ 4) :
    ∃ A ≤ M * ‖k‖^j, HasSum (fun i => p i * |dot k (X i)|^j) A := by
  obtain ⟨A,ha,hs⟩ := H.moment j h h'
  have hb (i : T) : p i * |dot k (X i)|^j ≤ p i * (2 * ‖X i‖)^j * ‖k‖^j := by
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      ((dot_abs _ _).trans (le_of_eq (by ring))) j) (H.nonneg i)
  have ht := (Summable.of_nonneg_of_le
    (fun i => mul_nonneg (H.nonneg i) (by positivity)) hb (hs.mul_right (‖k‖^j)).summable).hasSum
  exact ⟨_,(hasSum_le hb ht (hs.mul_right _)).trans
    (mul_le_mul_of_nonneg_right ha (by positivity)),ht⟩

lemma Centered.var_sum (H : Centered p X m M) (k : V) :
    HasSum (fun i => p i * (dot k (X i))^2 / 2) (halfVar p X k) ∧
    0 ≤ halfVar p X k ∧ halfVar p X k ≤ M * ‖k‖^2 := by
  obtain ⟨A,ha,hs⟩ := H.moment_dot k 2 le_rfl (by decide)
  simp only [sq_abs] at hs
  have hp : 0 ≤ A := by
    rw [← hs.tsum_eq]
    exact tsum_nonneg (fun i => mul_nonneg (H.nonneg i) (sq_nonneg _))
  have hd := hs.div_const 2
  rw [halfVar,hd.tsum_eq]
  exact ⟨hd,by positivity,by linarith⟩

private lemma sin3 (x : ℝ) : |sin x - x| ≤ 2 * |x|^3 := by
  rcases le_total |x| 1 with h | h
  · apply (abs_sub_le _ (x-x^3/6) _).trans
    rw [sub_right_comm x (x^3/6) x]
    simp only [sub_self,zero_sub,abs_neg,abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<6)]
    have hh := pow_le_pow_of_le_one (abs_nonneg _) h (show 3 ≤ 5 by decide)
    linarith [Real.sin_bound h,show 0 ≤ |x|^3 by positivity]
  · apply (abs_sub _ _).trans
    linarith [abs_sin_le_abs (x := x),pow_le_pow_right₀ h (show 1 ≤ 3 by decide)]

private lemma cos4 (x : ℝ) : |cos x - (1-x^2/2)| ≤ |x|^4 := by
  rcases le_total |x| 1 with h | h
  · linarith [Real.cos_bound h,show 0 ≤ |x|^4 by positivity]
  · have h₂ := pow_le_pow_right₀ h (show 2 ≤ 4 by decide)
    rw [sq_abs] at h₂
    rw [abs_of_nonneg (sub_nonneg.mpr one_sub_sq_div_two_le_cos)]
    linarith [cos_le_one x,sq_nonneg x]

private lemma exp2 {x : ℝ} (hx : 0 ≤ x) : |exp (-x) - (1-x)| ≤ x^2 := by
  rcases le_total x 1 with h | h
  · simpa only [Real.norm_eq_abs,sq_abs,neg_sq,show exp (-x)-1- -x = exp (-x)-(1-x) by ring] using
      Real.norm_exp_sub_one_sub_id_le (x := -x) (by simpa [abs_of_nonneg hx])
  · rw [abs_of_nonneg (by linarith [add_one_le_exp (-x)] : 0 ≤ exp (-x)-(1-x))]
    nlinarith [exp_le_one_iff.mpr (neg_nonpos.mpr hx)]

lemma Centered.imag (H : Centered p X m M) (k : V) :
    |(char p X k).im| ≤ 2*M*‖k‖^3 := by
  obtain ⟨A,ha,hs⟩ := H.moment_dot k 3 (by decide) (by decide)
  have h := (Complex.hasSum_im (H.char_sum k)).sub (H.mean k)
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,phase_im,
    sub_zero,← mul_sub] at h
  have he := h.norm_le_of_bounded (hs.mul_left 2) fun i => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (H.nonneg i)]
    linarith only [mul_le_mul_of_nonneg_left (sin3 (dot k (X i))) (H.nonneg i)]
  rw [Real.norm_eq_abs] at he
  linarith

lemma Centered.real (H : Centered p X m M) (k : V) :
    |(char p X k).re - leading (halfVar p X) k| ≤ (M+M^2)*‖k‖^4 := by
  obtain ⟨A,ha,hs⟩ := H.moment_dot k 4 (by decide) le_rfl
  obtain ⟨hv,hp,hu⟩ := H.var_sum k
  have h := (Complex.hasSum_re (H.char_sum k)).sub (H.total.sub hv)
  simp only [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,phase_re] at h
  have he := h.norm_le_of_bounded hs fun i => by
    rw [Real.norm_eq_abs,show p i*cos (dot k (X i)) - (p i - p i*dot k (X i)^2 / 2) =
        p i * (cos (dot k (X i)) - (1-dot k (X i)^2/2)) by ring,abs_mul,
      abs_of_nonneg (H.nonneg i)]
    exact mul_le_mul_of_nonneg_left (cos4 _) (H.nonneg i)
  rw [Real.norm_eq_abs] at he
  apply (abs_sub_le _ (1-halfVar p X k) _).trans
  rw [abs_sub_comm (1-_) _,leading]
  linarith only [he,ha,exp2 hp,pow_le_pow_left₀ hp hu 2]

end Melting.Upper

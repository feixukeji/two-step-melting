import Melting.Upper.Moments

noncomputable section
open Orientation Real MeasureTheory
namespace Melting.Upper

lemma phase_pair (x y : ℝ) (h : |x-y| ≤ π) :
    ‖phase x + phase y‖ ≤ 2 - (1/π^2)*(x-y)^2 := by
  have he : ‖phase x + phase y‖^2 = 2 + 2 * cos (x-y) := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      phase_re,phase_re,phase_im,phase_im,cos_sub]
    linarith only [sin_sq_add_cos_sq x,sin_sq_add_cos_sq y]
  have hc := cos_le_one_sub_mul_cos_sq h
  have hi := sq_nonneg (‖phase x + phase y‖ - 2)
  simp only [div_eq_mul_inv] at hc ⊢
  linarith

variable {p : T → ℝ} {X : T → V} {m M : ℝ}

private lemma Centered.two_atoms (H : Centered p X m M) (k : V) (i j : T) (hne : i ≠ j)
    (hi : m ≤ p i) (hj : m ≤ p j) :
    ‖char p X k‖ ≤ 1-2*m+m*‖phase (dot k (X i)) + phase (dot k (X j))‖ := by
  let f := fun x => phase (dot k (X x))
  have h₁ := ((H.char_sum k).sub (hasSum_ite_eq i ((m:ℂ)*f i))).sub
    (hasSum_ite_eq j ((m:ℂ)*f j))
  have h₂ := (H.total.sub (hasSum_ite_eq i m)).sub (hasSum_ite_eq j m)
  have h := h₁.norm_le_of_bounded h₂ fun x => by
    change ‖(p x:ℂ)*f x - _ - _‖ ≤ _
    by_cases hx : x = i
    · subst x
      simp [hne,← sub_mul,← Complex.ofReal_sub,f,phase_norm,abs_of_nonneg (sub_nonneg.mpr hi)]
    by_cases hy : x = j
    · subst x
      simp [hne.symm,← sub_mul,← Complex.ofReal_sub,f,phase_norm,abs_of_nonneg (sub_nonneg.mpr hj)]
    simp [hx,hy,f,phase_norm,abs_of_nonneg (H.nonneg x)]
  let z := (m:ℂ)*(f i + f j)
  have he : ‖char p X k - z‖ ≤ 1-2*m := by
    simpa only [z,mul_add,← sub_sub,show 1-2*m = 1-m-m by ring] using h
  have hz : ‖z‖ = m*‖f i + f j‖ := by
    rw [show z = _ from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos H.pos]
  exact (norm_le_norm_sub_add (char p X k) z).trans (add_le_add he hz.le)

lemma bz_norm {k : V} (hk : k ∈ bz) : ‖k‖ ≤ π := by
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_le,abs_le]
  exact ⟨⟨hk.1.1,hk.1.2.le⟩,⟨hk.2.1,hk.2.2.le⟩⟩

def rate (m : ℝ) := min (m / π^2) (m / 8)
lemma rate_pos (hm : 0 < m) : 0 < rate m := by unfold rate; positivity

lemma Centered.gap (H : Centered p X m M) {k : V} (hk : k ∈ bz) :
    ‖char p X k‖ ≤ gauss (rate m) k := by
  obtain ⟨i,j,hne,hi,hj,he⟩ := H.atoms k
  apply (H.two_atoms k i j hne hi hj).trans
  have hb := phase_pair _ _ (he.le.trans (bz_norm hk))
  rw [← sq_abs (_ - _),he] at hb
  apply le_trans _ (add_one_le_exp _)
  have hle := mul_le_mul_of_nonneg_right (min_le_left (m / π^2) (m / 8)) (sq_nonneg ‖k‖)
  have hb' := mul_le_mul_of_nonneg_left hb H.pos.le
  unfold rate
  simp only [div_eq_mul_inv] at hb' hle ⊢
  linarith only [hb',hle]

lemma Centered.lower (H : Centered p X m M) (k : V) : rate m * ‖k‖^2 ≤ halfVar p X k := by
  obtain ⟨i,j,_,hi,hj,he⟩ := H.atoms k
  have h (x : T) (hx : m ≤ p x) : m*dot k (X x)^2/2 ≤ halfVar p X k := by
    have hs := (H.var_sum k).1
    rw [← hs.tsum_eq]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx (sq_nonneg _))
      (by norm_num : (0:ℝ) ≤ 2)).trans
      (hs.summable.le_tsum x (fun a _ => div_nonneg (mul_nonneg (H.nonneg a) (sq_nonneg _))
        (by norm_num)))
  apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg ‖k‖)).trans
  rw [← he,sq_abs]
  linarith only [h i hi,h j hj,mul_nonneg H.pos.le (sq_nonneg (dot k (X i)+dot k (X j)))]

def taylorConst (m M : ℝ) := (3*M+M^2)*exp (rate m * π^2)

lemma Centered.fourier (H : Centered p X m M) :
    FourierBounds (rate m) (taylorConst m M) (char p X) (halfVar p X) := by
  have hc := rate_pos H.pos
  have hM := H.mpos
  have aux (k : V) (hk : k ∈ bz) (j : ℕ) :
      (3*M+M^2)*‖k‖^j ≤ taylorConst m M * ‖k‖^j * gauss (rate m) k := by
    unfold gauss taylorConst
    rw [mul_right_comm _ (exp _) _,mul_assoc _ (exp _) _,← exp_add]
    apply le_mul_of_one_le_right (by positivity)
    rw [one_le_exp_iff,neg_mul]
    linarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (bz_norm hk) 2) hc.le]
  refine ⟨hc,by unfold taylorConst; positivity,H.cont,?_,?_,H.lower,fun _ hk => H.gap hk,?_,?_⟩
  · exact Measurable.tsum (fun i => by unfold dot; fun_prop)
  · intro t k
    rw [halfVar,halfVar,← tsum_mul_left]
    apply tsum_congr
    intro i
    simp [dot]
    ring
  · intro k hk
    exact (H.imag k).trans ((mul_le_mul_of_nonneg_right (by nlinarith)
      (by positivity)).trans (aux k hk 3))
  · intro k hk
    exact (H.real k).trans ((mul_le_mul_of_nonneg_right (by nlinarith)
      (by positivity)).trans (aux k hk 4))

end Melting.Upper

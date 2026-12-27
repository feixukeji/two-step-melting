import Orientation.Joint.Kernel

/-! Remove the diagonal of the empirical average by taking arbitrarily
many independent copies. The proof integrates one coordinate at a time. -/
noncomputable section
open Real MeasureTheory
namespace Orientation.Joint

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

private theorem average_one (k : X → X → ℝ) (g : X → ℝ)
    (hpos : ∀ x, 0 ≤ g x) (hi : Integrable g μ) (hg : (∫ x, g x ∂μ) = 1)
    (sym : ∀ x y, k x y = k y x) (b : ℝ) (diag : ∀ x, k x x = b)
    (hs : ∀ n : ℕ, ∀ x : Fin n → X, 0 ≤ ∑ i, ∑ j, k (x i) (x j))
    (hk : ∀ x, Integrable (fun y => g y * k x y) μ)
    (hm : Integrable (fun x => g x * ∫ y, g y * k x y ∂μ) μ) :
    0 ≤ ∫ x, g x * ∫ y, g y * k x y ∂μ ∂μ := by
  let m (x : X) := ∫ y, g y * k x y ∂μ
  let M := ∫ x, g x * m x ∂μ
  have aux (n : ℕ) : ∀ t : ℕ, ∀ x : Fin t → X,
      0 ≤ (∑ i, ∑ j, k (x i) (x j)) + 2 * n * (∑ i, m (x i)) +
        n*b + n*(n-1:ℝ)*M := by
    induction n with
    | zero => simpa using hs
    | succ n ih =>
      intro t x
      let A := (∑ i, ∑ j, k (x i) (x j)) + b + 2 * n * (∑ i, m (x i)) +
        n*b + n*(n-1:ℝ)*M
      let F (y : X) := g y * A + 2 * (∑ i, g y * k (x i) y) + 2*n*(g y * m y)
      have hp (y : X) : 0 ≤ F y := by
        have hy := ih (t+1) (Fin.cons y x)
        simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,diag,Finset.sum_add_distrib,
          show ∀ i, k y (x i) = k (x i) y from fun i => sym y (x i)] at hy
        unfold F A
        rw [← Finset.mul_sum]
        linarith only [mul_nonneg (hpos y) hy]
      have h := integral_nonneg (μ := μ) (f := F) hp
      have ht := integrable_finsetSum Finset.univ (fun i _ => hk (x i))
      unfold F at h
      erw [integral_add ((hi.mul_const A).add (ht.const_mul 2)) (hm.const_mul (2*n)),
        integral_add (hi.mul_const _) (ht.const_mul _),integral_mul_const,hg,integral_const_mul,
        integral_const_mul,integral_finsetSum _ (fun i _ => hk (x i))] at h
      change 0 ≤ 1*A + 2*(∑ i, m (x i)) + 2*n*M at h
      unfold A at h
      push_cast
      linarith only [h]
  change 0 ≤ M
  by_contra! hn
  obtain ⟨n,hn'⟩ := exists_nat_gt (b / -M)
  have h := aux (n+1) 0 (fun i => Fin.elim0 i)
  simp only [Finset.univ_eq_empty,Finset.sum_empty,Nat.cast_add,Nat.cast_one] at h
  linarith only [h,mul_pos (show (0:ℝ) < n+1 by positivity)
    (sub_pos.mpr ((div_lt_iff₀ (neg_pos.mpr hn)).mp hn'))]

theorem average (k : X → X → ℝ) (g : X → ℝ)
    (hpos : ∀ x, 0 ≤ g x) (hi : Integrable g μ) (hg : 0 < ∫ x, g x ∂μ)
    (sym : ∀ x y, k x y = k y x) (b : ℝ) (diag : ∀ x, k x x = b)
    (hs : ∀ n : ℕ, ∀ x : Fin n → X, 0 ≤ ∑ i, ∑ j, k (x i) (x j))
    (hk : ∀ x, Integrable (fun y => g y * k x y) μ)
    (hm : Integrable (fun x => g x * ∫ y, g y * k x y ∂μ) μ) :
    0 ≤ ∫ x, g x * ∫ y, g y * k x y ∂μ ∂μ := by
  let a := (∫ x, g x ∂μ)⁻¹
  have ha : 0 < a := inv_pos.mpr hg
  have h := average_one k (fun x => a * g x) (fun x => mul_nonneg ha.le (hpos x))
    (hi.const_mul a) (by rw [integral_const_mul]; exact inv_mul_cancel₀ hg.ne')
    sym b diag hs (fun x => by simp_rw [mul_assoc]; exact (hk x).const_mul a) (by
      simp_rw [mul_assoc,integral_const_mul,mul_left_comm (g _) a]
      exact (hm.const_mul a).const_mul a)
  simp_rw [mul_assoc,integral_const_mul,mul_left_comm (g _) a,integral_const_mul] at h
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h ha) ha

theorem Compare.test {ι : Type} [Fintype ι] {k : ι → ι → ℝ} {u : ι → ℝ} {r : ℝ}
    (h : Compare k u r) :
    0 ≤ ∑ i, ∑ j, k i j * (cos (u i - u j) - exp (-r)) := by
  have hh := (h 0).2 0
  simp only [neg_zero,exp_zero,one_mul,zero_add,zero_sub,waveSum,Pi.zero_apply,sub_zero,cos_zero,
    mul_one,Pi.neg_apply,show ∀ a b : ℝ, -a - -b = -(a-b) from by intros; ring,cos_neg] at hh
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  linarith only [hh]

end Orientation.Joint

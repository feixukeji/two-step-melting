import Melting.HotPin

/-! Extraction of uniform bulk exponential decay from the two-source
component estimate. We use the distance of the first source to the
exterior, sufficient for the bulk theorem. -/
noncomputable section
open Orientation Real Finset
namespace Melting.Hot

def sumTo (c : ℝ) (S : Finset ℕ) : ℝ := ∑ n ∈ S, (3*(n+1) : ℝ) * (36:ℝ)^n * c^n

lemma support_tail {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ 1/288)
    (S : Finset ℕ) (r : ℝ) (hr : ∀ n ∈ S, r ≤ n) :
    sumTo c S ≤ 6 * exp (-(log 2) * r) := by
  have hb : (∑ n ∈ S, ((1/2:ℝ)^n)) ≤ 2 := by
    have hh := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    apply le_trans (hh.sum_le_tsum S (fun _ _ => by positivity))
    rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
    norm_num
  have ht (n : ℕ) : (n:ℝ)+1 ≤ (2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ,Nat.cast_succ]; linarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    _ ≤ ∑ n ∈ S, 3 * exp (-(log 2) * r) * ((1/2:ℝ)^n) := by
      apply sum_le_sum
      intro n hn
      have he : ((1/2:ℝ)^n) ≤ exp (-(log 2) * r) := by
        rw [one_div,inv_pow,← exp_log (by norm_num : 0 < (2:ℝ))] -- only the base and log argument
        rw [← exp_nat_mul,← exp_neg,log_exp,exp_le_exp]
        linarith [mul_le_mul_of_nonneg_left (hr n hn) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
      apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
        (by norm_num : (0:ℝ) ≤ 3)) (by positivity : 0 ≤ (1/2:ℝ)^n))
      rw [mul_assoc 3, mul_assoc 3, mul_assoc 3, mul_assoc ((n:ℝ)+1),← mul_pow,← mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (mul_le_mul_of_nonneg_right (ht n) (by positivity : 0 ≤ (36*c)^n)).trans
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left hb (exp_nonneg (-(log 2)*r))]

/-- The constant absorbs all marked edges. The set of possible edge
counts may vary with the box and the two sources. -/
def ComponentTail (F : Corr) (δ : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ c ≤ 1/288 ∧
    ∀ Λ x y, Bulk δ Λ x y → ∃ S : Finset ℕ, (∀ n ∈ S, δ*radius x y ≤ n) ∧
      F Λ x y ≤ C * sumTo c S

theorem exp_of_tail {F U : Corr} {δ : ℝ} (hd : Valid δ)
    (hle : ∀ Λ, IsBox Λ → ∀ x y, F Λ x y ≤ U Λ x y)
    (ht : ComponentTail U δ) : ExpUpper (Bulk δ) F := by
  obtain ⟨C,c,hC,hc,hu,hh⟩ := ht
  refine ⟨C*6,log 2 * δ,by positivity,mul_pos (log_pos (by norm_num)) hd.1,?_⟩
  intro Λ x y hy
  obtain ⟨S,hS,he⟩ := hh Λ x y hy
  apply ((hle Λ hy.1 x y).trans he).trans
  rw [mul_assoc,neg_mul_eq_neg_mul,mul_assoc (-(log 2))]
  exact mul_le_mul_of_nonneg_left (support_tail hc hu S _ hS) hC.le

def ComponentEstimate : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w E β : ℝ, 0 < w → 0 < E → 0 < β →
    β*(1+E) < ε → ∀ δ, Valid δ →
      ComponentTail (fun Λ x y => pinned Λ w E β (theta x y)) δ ∧
      ∀ v, Wave v → ComponentTail (fun Λ x y => pinned Λ w E β (pos v x y)) δ

theorem liquid_of_components (h : ComponentEstimate) : H := by
  obtain ⟨ε,he,h⟩ := h
  refine ⟨ε,he,?_⟩
  intro w E β hw hE hb ht δ hd
  obtain ⟨h₁,h₂⟩ := h w E β hw hE hb ht δ hd
  constructor
  · exact exp_of_tail hd (fun Λ hΛ x y =>
      pin_Q hΛ hw hE hb (angular Λ p x y) (theta x y) (angular_eq _ _ _)) h₁
  · intro v hv
    refine exp_of_tail hd ?_ (h₂ v hv)
    intro Λ hΛ x y
    obtain ⟨F,hF⟩ := position_eq (Λ := Λ) x y hv.1
    exact pin_Q hΛ hw hE hb F (pos v x y) hF

end Melting.Hot

import Melting.Lower.Product

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

open Orientation.Joint (damp branchCost Compare)

private lemma residual_square {κ ξ : Type} [Fintype κ] (D : Finset ξ)
    (p : ξ → ℝ) (v : κ → ξ → ℝ) (c : κ → ℝ) (d : ℝ)
    (ho : ∀ e i j, i ≠ j → v i e * v j e = 0)
    (hv : ∀ i, ∑ e ∈ D, v i e ^ 2 ≤ d)
    (he : ∀ i, ∑ e ∈ D, v i e * p e = d * c i) :
    (∑ e ∈ D, (p e - ∑ i, c i * v i e)^2) +
       ∑ i, (c i * √(d - ∑ e ∈ D, v i e ^ 2))^2 =
    (∑ e ∈ D, p e ^ 2) - d * ∑ i, c i ^ 2 := by
  classical
  have hsq (e : ξ) : (∑ i, c i * v i e)^2 = ∑ i, c i ^2 * v i e ^2 := by
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Fintype.sum_eq_single i]
    · ring
    · intro j hj
      rw [mul_mul_mul_comm,ho e i j hj.symm,mul_zero]
  have hid (e : ξ) : (p e - ∑ i, c i * v i e)^2 =
      p e^2 - ∑ i, (2*c i * (v i e * p e) - c i^2 * v i e^2) := by
    rw [sub_sq,hsq,Finset.sum_sub_distrib,Finset.mul_sum]
    rw [show (∑ i, 2*p e*(c i*v i e)) = ∑ i, 2*c i*(v i e*p e) from
      Finset.sum_congr rfl (by intros; ring)]
    ring
  simp_rw [hid]
  rw [Finset.sum_sub_distrib,Finset.sum_comm,sub_add,Finset.mul_sum]
  congr 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,he,mul_pow,
    sq_sqrt (sub_nonneg.mpr (hv i))]
  ring


variable {α ι ξ : Type} [Fintype α] [Fintype ι] [Fintype ξ]
  {ρ : α → Charges} {m : α → ℕ} {C : ℝ} {K : α → ℝ}

structure Readings (A : ι → ξ → ℝ) (q : ι → Charges)
    (ρ : α → Charges) (m : α → ℕ) (C : ℝ) where
  v : TestIndex m → ξ → ℝ
  orth : ∀ e i j, i ≠ j → v i e * v j e = 0
  bound : ∀ i, ∑ e, v i e ^ 2 ≤ C⁻¹
  coeff : TestIndex m → Charges →+ ℝ
  eval : ∀ i p, ∑ e, v i e * A p e = C⁻¹ * coeff i (q p)
  pick : ∀ i a, coeff i (ρ a) = if a = i.1 then 1 else 0

variable {A : ι → ξ → ℝ} {q : ι → Charges}

def residual (W : Readings A q ρ m C) (p : ι) (e : ξ) :=
  A p e - ∑ i, W.coeff i (q p) * W.v i e

def extra (W : Readings A q ρ m C) (p : ι) (i : TestIndex m) :=
  W.coeff i (q p) * √(C⁻¹ - ∑ e, W.v i e ^ 2)

def normDiff (A : ι → ξ → ℝ) (p r : ι) := ∑ e, (A p e - A r e)^2

omit [Fintype ι] in
theorem gram_split (W : Readings A q ρ m C) (p r : ι)
    (c : α → ℤ) (he : q p - q r = ∑ a, c a • ρ a) :
    normDiff (residual W) p r + normDiff (extra W) p r =
    normDiff A p r - C⁻¹ * ∑ a, (m a : ℝ) * (c a : ℝ)^2 := by
  have h (i : TestIndex m) : W.coeff i (q p) - W.coeff i (q r) = c i.1 := by
    rw [← map_sub,he,map_sum]
    simp only [map_zsmul,W.pick]
    simp [zsmul_eq_mul]
  have hp (i : TestIndex m) : ∑ e, W.v i e * (A p e - A r e) =
      C⁻¹ * (W.coeff i (q p) - W.coeff i (q r)) := by
    simp only [mul_sub,sum_sub_distrib,W.eval]
  have hh := residual_square univ (fun e => A p e - A r e) W.v
    (fun i => W.coeff i (q p) - W.coeff i (q r)) C⁻¹ W.orth W.bound hp
  have hsum : ∑ i, (W.coeff i (q p) - W.coeff i (q r))^2 =
      ∑ a, (m a : ℝ) * (c a : ℝ)^2 := by simp [h,TestIndex,Fintype.sum_sigma]
  rw [hsum] at hh
  simp only [sub_mul,Finset.sum_sub_distrib] at hh
  unfold normDiff
  rw [← hh]
  congr 1
  exact sum_congr rfl fun e _ => by unfold residual; ring

lemma damp_zero {β : ℝ} (hρ : ∀ a, ρ a ≠ 0) (x : α → Charges →+ Charges) (q : Charges)
    (hz : productWeight ρ x K q = 0) :
    productWeight ρ x (damp K m β C) q = 0 := by
  by_contra hn
  obtain ⟨c,_,hc⟩ := product_cases _ _ _ _ hn
  exact hn (by rw [product_damping ρ hρ x K m β C q c hc,hz,zero_mul])


omit [Fintype ι] in
lemma split_kernel (W : Readings A q ρ m C) (hC : 0 < C)
    (hρ : ∀ a, ρ a ≠ 0) (x : α → Charges →+ Charges) (K : α → ℝ) (p r : ι) :
    productWeight ρ x (damp K m 1 C) (q p - q r) *
      exp (-(1/2) * normDiff (residual W) p r / 2) *
      exp (-(1/2) * normDiff (extra W) p r / 2) =
    productWeight ρ x K (q p - q r) * exp (-normDiff A p r / 4) := by
  by_cases hz : productWeight ρ x K (q p - q r) = 0
  · rw [damp_zero hρ x _ hz,hz,zero_mul,zero_mul,zero_mul]
  obtain ⟨c,he,hc⟩ := product_cases _ _ _ _ hz
  rw [product_damping ρ hρ x K m 1 C _ c hc,mul_assoc,mul_assoc,← exp_add,← exp_add]
  congr 2
  rw [← add_div,← mul_add,gram_split W p r c he]
  field_simp
  ring

theorem branch_compare (W : Readings A q ρ m C) (hC : 0 < C)
    (hρ : ∀ a, ρ a ≠ 0) (x : α → Charges →+ Charges) (s : ξ → ℝ)
    (h : Charges →+ ℝ) (δ : α → ℝ)
    (hz : ∀ a, |damp K m 1 C a| ≤ 1/4)
    (hd : ∀ a, ∃ n : ℤ, h (ρ a) = δ a + n * (2*π)) :
    Compare (fun i j => exp (-normDiff A i j / 2) * productWeight ρ x K (q i - q j))
      (fun i => h (q i) + ∑ e, s e * A i e)
      (branchCost (damp K m 1 C) δ + ∑ e, s e^2) := by
  have hb : (0:ℝ) < 1/2 := by norm_num
  have h₁ := product_compare ρ hρ x q h _ δ hz hd
  have h₂ := h₁.bonds hb univ (fun e i => residual W i e) 0
  have h₃ := h₂.bonds hb univ (fun t i => extra W i t) 0
  simp only [Pi.zero_apply,zero_smul,Finset.sum_const_zero,add_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,zero_div] at h₃
  have h₄ : Compare (fun i j => productWeight ρ x K (q i - q j) * exp (-normDiff A i j / 4))
      (fun i => h (q i)) (branchCost (damp K m 1 C) δ) := by
    unfold branchCost
    convert h₃ using 1
    funext i j
    exact (split_kernel W hC hρ x K i j).symm
  convert h₄.bonds hb univ (fun e i => A i e) s using 1
  · funext i j
    rw [mul_comm,mul_assoc,← exp_add]
    unfold normDiff
    congr 2
    ring
  · funext i
    simp [Finset.sum_apply]
  · norm_num
end Melting.Lower

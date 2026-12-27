import Orientation.Joint.Product

/-! Full comparison for a single product. Half of the elastic quadratic
form pays for the activities and the other half pays for the applied stress. -/
noncomputable section
open Real
namespace Orientation.Joint
variable {Λ : Region} {α ι : Type} [Fintype α] [Fintype ι]
  {ρ : α → Charges} {m : α → ℕ} {C β : ℝ} {K : α → ℝ}

def physical (ρ : α → Charges) (a : α) (f : Face) := lat (ρ a f)

lemma charge_combine (q : Charges) (c : α → ℤ)
    (he : q = ∑ a, c a • ρ a) (f : Face) :
    lat (q f) = combine (physical ρ) (fun a => (c a:ℝ)) f := by
  rw [he,Finset.sum_apply]
  change latticeMap _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => lattice_smul (c a) (ρ a f)

lemma damp_zero (hρ : ∀ a, ρ a ≠ 0) (x : α → Charges →+ Charges) (q : Charges)
    (hz : productWeight ρ x K q = 0) :
    productWeight ρ x (damp K m β C) q = 0 := by
  by_contra hn
  obtain ⟨c,_,hc⟩ := product_cases _ _ _ _ hn
  exact hn (by rw [product_damping ρ hρ x K m β C q c hc,hz,zero_mul])

def halfEnergy (β : ℝ) (p : Sample Λ) :=
  exp (-(β/2) * (∑ e ∈ edges Λ, elong p e ^ 2) / 2)

lemma split_kernel (A : AiryTests (faces Λ) (physical ρ) m C) (hC : 0 < C)
    (hρ : ∀ a, ρ a ≠ 0) (x : α → Charges →+ Charges) (K : α → ℝ)
    (β : ℝ) (p q : Sample Λ) :
    productWeight ρ x (damp K m β C) (charge p - charge q) *
      exp (-(β/2) * (∑ e ∈ edges Λ, (remainder A p e - remainder A q e)^2) / 2) *
      exp (-(β/2) * (∑ i, (extra A p i - extra A q i)^2) / 2) =
    productWeight ρ x K (charge p - charge q) * halfEnergy β (p-q) := by
  by_cases hz : productWeight ρ x K (charge p - charge q) = 0
  · rw [damp_zero hρ x _ hz,hz,zero_mul,zero_mul,zero_mul]
  obtain ⟨c,he,hc⟩ := product_cases _ _ _ _ hz
  have H := split_square A hC p q
  rw [split_coefficients A p q (fun a => (c a:ℝ)) (fun f _ => charge_combine _ c he f)] at H
  rw [product_damping ρ hρ x K m β C _ c hc,halfEnergy,mul_assoc,mul_assoc,← exp_add,← exp_add]
  congr 2
  rw [← add_div,← mul_add,H]
  field_simp
  ring

def branchCost (z δ : α → ℝ) := ∑ a, 3/2 * |z a| * δ a ^ 2

theorem half_compare (p : ι → Sample Λ) (hb : 0 < β) (hC : 0 < C)
    (A : AiryTests (faces Λ) (physical ρ) m C) (hρ : ∀ a, ρ a ≠ 0)
    (x : α → Charges →+ Charges) (h : Face → V) (δ : α → ℝ)
    (hz : ∀ a, |damp K m β C a| ≤ 1/4)
    (hd : ∀ a, ∃ n : ℤ, probe (faces Λ) h (ρ a) = δ a + n * (2*π)) :
    Compare (fun i j => productWeight ρ x K (charge (p i) - charge (p j)) *
      halfEnergy β (p i - p j)) (fun i => probe (faces Λ) h (charge (p i)))
      (branchCost (damp K m β C) δ) := by
  have hβ : 0 < β/2 := by positivity
  have h₁ := product_compare ρ hρ x (fun i => charge (p i)) (probe (faces Λ) h) _ δ hz hd
  have h₂ := h₁.bonds hβ (edges Λ) (fun e i => remainder A (p i) e) 0
  have h₃ := h₂.bonds hβ Finset.univ (fun t i => extra A (p i) t) 0
  simp only [Pi.zero_apply,zero_smul,Finset.sum_const_zero,add_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,zero_div,split_kernel A hC hρ x K β] at h₃
  exact h₃

def elasticFactor (β : ℝ) (p : Sample Λ) := exp (-β * elastic Λ 0 0 (fill Λ 0 p))

theorem branch_compare (p : ι → Sample Λ) (hb : 0 < β) (hC : 0 < C)
    (A : AiryTests (faces Λ) (physical ρ) m C) (hρ : ∀ a, ρ a ≠ 0)
    (x : α → Charges →+ Charges) (s : Edge → ℝ) (h : Face → V) (δ : α → ℝ)
    (hz : ∀ a, |damp K m β C a| ≤ 1/4)
    (hd : ∀ a, ∃ n : ℤ, probe (faces Λ) h (ρ a) = δ a + n * (2*π)) :
    Compare (fun i j => elasticFactor β (p i-p j) *
      productWeight ρ x K (charge (p i-p j))) (fun i => obs s h (p i))
      (extensionCost Λ s / β + branchCost (damp K m β C) δ) := by
  have hh := (half_compare p hb hC A hρ x h δ hz hd).bonds
    (show 0 < β/2 by positivity) (edges Λ) (fun e i => elong (p i) e) s
  convert hh using 1
  · funext i j
    rw [show charge (p i-p j) = charge (p i) - charge (p j) from funext (charge_sub _ _),
      mul_comm, mul_assoc,halfEnergy,← exp_add,elasticFactor]
    congr 2
    simp only [elastic,zero_mul,add_zero,← show elong (p i-p j) = P (B (fill Λ 0 (p i-p j)))
       from rfl,elong_sub]
    ring
  · funext i
    simp [obs_eq,probe,Finset.sum_apply,Finset.sum_neg_distrib,sub_eq_add_neg,add_comm]
  · unfold extensionCost
    rw [show 2 * (β / 2) = β by ring,add_comm]

end Orientation.Joint

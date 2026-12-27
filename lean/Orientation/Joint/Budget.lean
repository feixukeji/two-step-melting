import Orientation.Joint.Multiplicity

/-! Uniform control of the phase cost in either test class. -/
noncomputable section
open Real Finset
namespace Orientation.Joint

lemma absorb {t W L z : ℝ} {j : ℕ} (ht : 8 ≤ t) (hw : 1 ≤ W) (hj : (j:ℝ) ≤ L)
    (hz : |z| ≤ exp (-t*(W+L))) :
    |z| * ((2:ℝ)^j)^2 * W^2 ≤ exp (-t/2) * decay j := by
  have he : ((2:ℝ)^j)^5 ≤ exp (5*(j:ℝ)) := by
    rw [show (5:ℝ)*(j:ℝ) = (↑(5:ℕ):ℝ)*j by norm_num,exp_nat_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [← mul_one (j:ℝ),exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
  have hw' : W^2 ≤ exp (2*W) := by
    rw [two_mul,exp_add,← pow_two]
    exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp W]) _
  rw [decay,one_div,inv_pow,inv_eq_one_div]
  field_simp
  calc
    _ = |z| * ((2:ℝ)^j)^5 * W^2 := by ring
    _ ≤ exp (-t*(W+L)) * exp (5*(j:ℝ)) * exp (2*W) :=
      mul_le_mul (mul_le_mul hz he (by positivity) (exp_nonneg _)) hw' (sq_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← exp_add,← exp_add,exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hj (by linarith : 0 ≤ t),
        mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg j : (0:ℝ) ≤ j)]

variable {α : Type} [Fintype α] {Λ : Region} {ρ : α → Charges}
  {o : α → Face} {J : α → ℕ} {z : α → ℝ} {t H : ℝ} {h : Face → V}

lemma charges_weigh {F : Finset Face} {q : Charges} (hs : ∀ f, f ∉ F → q f = 0) (hn : q ≠ 0) :
    1 ≤ weightSq F q := by
  obtain ⟨f,hf⟩ := Function.ne_iff.mp hn
  have he : f ∈ F := by_contra fun hh => hf (hs f hh)
  exact (lattice_gap hf).trans (single_le_sum (f := fun i => sq (lat (q i)))
    (fun _ _ => sq_nonneg' _) he)

lemma local_budget (hb : phaseBudget Λ h H)
    (ho : Function.Injective o) (hf : ∀ a, o a ∈ faces Λ)
    (hs : ∀ a, inside (faces Λ) (ρ a) (o a) (2^J a)) :
    ∃ M : α → ℝ, (∀ a, 0 ≤ M a) ∧
      (∀ a f, f ∈ faces Λ → ρ a f ≠ 0 → Close (h f) (h (o a)) (6 * (2:ℝ)^J a * √(M a))) ∧
      ∑ a, decay (J a) * M a ≤ 100 * H := by
  rcases hb with ⟨R,hr,he⟩ | ⟨L,hl,hg,hL⟩
  · let c := fun e => sq (dual h e - R e)
    let M (a : α) := ∑ e ∈ nearby (o a) (J a), c e
    have hc (e) : 0 ≤ c e := sq_nonneg' _
    refine ⟨M,fun _ => sum_nonneg fun e _ => hc e,?_,weighted_boxes o ho J c hc he⟩
    intro a f h' hn
    have hh := dual_path h R hr (o a) f (2^J a) (one_le_pow₀ (by norm_num))
      (hs a f h' hn) (M a) (fun e he' => single_le_sum (f := c)
        (fun i _ => hc i) (mem_product.mpr ⟨he',mem_univ _⟩))
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hh
  · refine ⟨fun _ => L,fun _ => hl,?_,?_⟩
    · intro a f h' hn
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using
        lip_close (hf a) (one_le_pow₀ (by norm_num)) (hs a) hl hg f h' hn
    have hcard : (Fintype.card α : ℝ) ≤ (faces Λ).card := by
      exact_mod_cast (Fintype.card_le_of_injective (fun a => (⟨o a,hf a⟩ : ↥(faces Λ)))
        (fun i j he => ho (congrArg Subtype.val he)) |>.trans_eq (Fintype.card_coe _))
    calc
      _ ≤ ∑ _a : α, L := sum_le_sum fun i _ => mul_le_of_le_one_left hl (decay_le _)
      _ = (Fintype.card α : ℝ) * L := by simp
      _ ≤ H := (mul_le_mul_of_nonneg_right hcard hl).trans hL
      _ ≤ _ := by linarith [(show 0 ≤ (↑(faces Λ).card:ℝ) * L by positivity)]

theorem phase_cost (hb : phaseBudget Λ h H)
    (ho : Function.Injective o) (hf : ∀ a, o a ∈ faces Λ)
    (hs : ∀ a, inside (faces Λ) (ρ a) (o a) (2^J a))
    (hn : ∀ a, ∑ f ∈ faces Λ, ρ a f = 0)
    (hw : ∀ a, 1 ≤ weightSq (faces Λ) (ρ a))
    (ht : 8 ≤ t) (hz : ∀ a, |z a| ≤ exp (-t*(weightSq (faces Λ) (ρ a) + J a))) :
    ∃ δ : α → ℝ, (∀ a, ∃ n : ℤ, probe (faces Λ) h (ρ a) = δ a + n * (2*π)) ∧
      branchCost z δ ≤ 5400 * exp (-t/2) * H := by
  obtain ⟨M,hm,hc,hM⟩ := local_budget hb ho hf hs
  have hc' (a : α) (f : Face) (hf' : f ∈ faces Λ) (hn' : ρ a f ≠ 0) :
      Close (h f) (h (o a)) (6 * ((2^J a:ℕ):ℝ) * √(M a)) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hc a f hf' hn'
  choose δ hδ hd using fun a => cluster_phase (hn a) h (o a) (2^J a) (M a) (hm a) (hc' a)
  refine ⟨δ,hδ,?_⟩
  calc
    _ ≤ 54 * exp (-t/2) * ∑ a, decay (J a) * M a := by
      rw [branchCost,mul_sum]
      apply sum_le_sum
      intro a _
      have hh := absorb ht (hw a) (le_refl (J a:ℝ)) (hz a)
      have h' := hd a
      push_cast at h'
      linarith only [mul_le_mul_of_nonneg_right hh (hm a),
        mul_le_mul_of_nonneg_left h' (abs_nonneg (z a))]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hM (exp_nonneg (-t/2))]

end Orientation.Joint

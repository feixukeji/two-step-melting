import Melting.Lower.Modular
import Melting.Lower.Gram

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

open Orientation.Joint (nearby weighted_boxes decay branchCost damp level total level_total)
variable [d₀ : Regime] {F : Finset Face} {H : Face → V} {k : Face → ℝ} {M : ℝ}

theorem cluster_phase (A : Modular H k M) {q : Charges}
    (hn : ∑ f ∈ F, q f = 0) (o : Face) (j : ℕ) (hs : inside F q o (2^j)) :
    let L := ∑ e ∈ nearby o j, edgeCost A.U A.v e
    ∃ δ : ℝ, (∃ n : ℤ, probe F (field H k) q = δ + n * (2*π)) ∧
      δ^2 ≤ 17424 * ((2:ℝ)^j)^4 * weightSq F q ^ 2 * L := by
  intro L
  have hm : 0 ≤ L := sum_nonneg fun _ _ => edgeCost_nn _ _ _
  let d := (2:ℝ)^j
  have h (f : Face) : ∃ n : ℤ,
      |field H k f (q f) - field H k o (q f) - n * (2*π)| ≤
        132 * d^2 * √L * mass f (q f) ∨ f ∉ F := by
    by_cases hf : f ∈ F
    · by_cases hz : q f = 0
      · exact ⟨0,Or.inl (by simp [hz])⟩
      have he := hs f hf hz
      have hp := mass_nonneg f (q f)
      have hc := dual_path (fun g => field H k g (q f)) o f (2^j) (one_le_pow₀ (by norm_num)) he
        (22 * ((2^j:ℕ):ℝ) * √L * mass f (q f)) (by positivity)
        (fun e h' => A.step _ _ _ (one_le_pow₀ (by norm_num)) he h' _
          (single_le_sum (f := edgeCost A.U A.v) (fun i _ => edgeCost_nn _ _ _)
            (mem_product.mpr ⟨h',mem_univ _⟩)))
      obtain ⟨n,h'⟩ := hc
      refine ⟨n,Or.inl (h'.trans_eq ?_)⟩
      unfold d; push_cast; ring
    · exact ⟨0,Or.inr hf⟩
  choose n hn' using h
  let r := fun f => field H k f (q f) - field H k o (q f) - n f * (2*π)
  refine ⟨∑ f ∈ F, r f,⟨∑ f ∈ F, n f,?_⟩,?_⟩
  · simp only [probe,AddMonoidHom.coe_mk,ZeroHom.coe_mk,r,sum_sub_distrib,
      ← map_sum,hn,map_zero,sub_zero,Int.cast_sum,← sum_mul,sub_add_cancel]
  · have hb : |∑ f ∈ F, r f| ≤ 132 * d^2 * √L * weightSq F q := by
      apply (abs_sum_le_sum_abs _ _).trans
      rw [weightSq,mul_sum]
      exact sum_le_sum fun i hi => (hn' i).resolve_right (not_not.mpr hi)
    have hh := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs,mul_pow,mul_pow,sq_sqrt hm] at hh
    unfold d at hh
    linarith only [hh]

omit d₀ in
lemma absorb {t W L z : ℝ} {j : ℕ} (ht : 8 ≤ t) (hw : 1 ≤ W) (hj : (j:ℝ) ≤ L)
    (hz : |z| ≤ exp (-t*(W+L))) :
    |z| * ((2:ℝ)^j)^4 * W^2 ≤ exp (-t/2) * decay j := by
  have he : ((2:ℝ)^j)^7 ≤ exp (7*(j:ℝ)) := by
    rw [show (7:ℝ)*(j:ℝ) = (↑(7:ℕ):ℝ)*j by norm_num,exp_nat_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [← mul_one (j:ℝ),exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
  have hw' : W^2 ≤ exp (2*W) := by
    rw [two_mul,exp_add,← pow_two]
    exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp W]) _
  rw [decay,one_div,inv_pow,inv_eq_one_div]
  field_simp
  calc
    _ = |z| * ((2:ℝ)^j)^7 * W^2 := by ring
    _ ≤ exp (-t*(W+L)) * exp (7*(j:ℝ)) * exp (2*W) :=
      mul_le_mul (mul_le_mul hz he (by positivity) (exp_nonneg _)) hw' (sq_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← exp_add,← exp_add,exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hj (by linarith : 0 ≤ t),
        mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg j : (0:ℝ) ≤ j)]


variable {B : Finset Block} {n : ℕ} {u t : ℝ}

theorem phase_cost (A : Modular H k M) (hp : packing B) (hv : ∀ b ∈ B, terminal F u n b)
    (z : ↥B → ℝ) (ht : 8 ≤ t)
    (hz : ∀ i : ↥B, |z i| ≤ exp (-t * (weightSq F i.val.q + total n i.val.S))) :
    ∃ δ : ↥B → ℝ, (∀ i, ∃ m : ℤ, probe F (field H k) (labels B i) = δ i + m*(2*π)) ∧
      branchCost z δ ≤ 2613600 * exp (-t/2) * M := by
  let o (i : ↥B) := root i.val
  let J (i : ↥B) := level i.val.S
  have hb (i : ↥B) := (hv i i.property).1
  have hr (i : ↥B) : o i ∈ i.val.S := (hb i).root_mem
  have ho : Function.Injective o := by
    intro b c hh
    by_contra hn
    have hd := hp b.property c.property (fun hv => hn (Subtype.ext hv))
    exact disjoint_left.mp hd (hr b) (hh.symm ▸ hr c)
  choose δ hδ hd using fun i : ↥B => cluster_phase A (hv i i.property).2.2.2.1 (o i)
    (J i) ((hb i).inside' (hr i))
  have hw := weighted_boxes o ho J _ (edgeCost_nn A.U A.v) A.cost
  refine ⟨δ,hδ,?_⟩
  apply le_trans (b := 26136 * exp (-t/2) *
    (∑ i, decay (J i) * ∑ e ∈ nearby (o i) (J i), edgeCost A.U A.v e))
  swap
  · linarith only [mul_le_mul_of_nonneg_left hw (exp_nonneg (-t/2))]
  rw [branchCost,mul_sum]
  apply sum_le_sum
  intro i _
  have hh : 1 ≤ weightSq F i.val.q :=
    (show (1:ℝ) ≤ i.val.S.card by exact_mod_cast card_pos.mpr (hb i).1).trans (card_weight (hb i))
  have hx := absorb ht hh (Nat.cast_le.mpr (level_total n (hb i).1)) (hz i)
  have hm : 0 ≤ ∑ e ∈ nearby (o i) (J i), edgeCost A.U A.v e :=
    sum_nonneg fun _ _ => edgeCost_nn _ _ _
  unfold J at *
  linarith only [mul_le_mul_of_nonneg_right hx hm,mul_le_mul_of_nonneg_left (hd i) (abs_nonneg (z i))]
end Melting.Lower

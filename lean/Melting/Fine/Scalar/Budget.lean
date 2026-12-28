import Melting.Fine.Scalar.BondRule

/-! Uniform control of the sum of local interactions at a coordinate,
including the tail with more than a prescribed number of edges. -/
noncomputable section
open Orientation Real Finset
open Melting.Fine.Upper (SetE Connected parts part_mem)
open Melting.Upper (grid_symm square mem_square card_square)
open scoped Classical
namespace Melting.Fine.Scalar.Gas
local notation "ρ" => Melting.Upper.grid
variable {w β r L : ℝ} {n : ℕ}

def minRadius (w β : ℝ) := (100000*1024*factor w β^3) * (32*65536)
structure Warm (w β r L : ℝ) : Prop where
  p : Parameters w β r
  thin : Thin r L
  enough : minRadius w β ≤ L

lemma weight_bound (h : Warm w β r L) {d : ℕ} (hd : 1 ≤ d) :
    weight w β L d ≤ 1/100000*(1/65536:ℝ)^d := by
  have hl := one_pos.trans h.thin.big
  have hf := factor_le w β
  have hp : 0 ≤ factor w β := zero_le_one.trans hf
  have hc : 1 ≤ 100000*1024*factor w β^3 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hf)
  have he : 100000*1024*factor w β^3*(32*65536)^d ≤ L^d := by
    apply le_trans _ (pow_le_pow_left₀ (by unfold minRadius; positivity) h.enough d)
    rw [minRadius,mul_pow _ (32*65536)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using pow_le_pow_right₀ hc hd
  have hs : (d:ℝ) ≤ 2^d := by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
  unfold weight amount
  grw [hs]
  rw [div_pow,one_pow]
  field_simp
  rw [← pow_mul,mul_comm d 5,pow_mul]
  rw [mul_pow (32:ℝ),show (32:ℝ) = 2^5 by norm_num] at he
  linarith only [he]

lemma count_at (i : Index n) (S : Finset SetE) (d : ℕ)
    (hc : ∀ A ∈ S, Connected A ∧ i ∈ neighborhood n A ∧ A.card = d) :
    (S.card:ℝ) ≤ 1014 * 16384^d := by
  let E := square i.1 (d+6) ×ˢ (univ : Finset (Fin 3))
  let F := fun e => S.filter fun A => e ∈ A
  have hs : S ⊆ E.biUnion F := by
    intro A ha
    obtain ⟨_,hi,he⟩ := hc A ha
    obtain ⟨e,heA,hg⟩ := (mem_filter.mp hi).2
    rw [he,grid_symm] at hg
    exact mem_biUnion.mpr ⟨e,mem_product.mpr ⟨mem_square.mpr hg,mem_univ _⟩,
      mem_filter.mpr ⟨ha,heA⟩⟩
  have ht (e) (_ : e ∈ E) : (F e).card ≤ 2*4096^d := by
    simpa only [card_singleton,pow_one] using Hot.count_with_marks {e} d (F e)
      (fun A ha => by
        obtain ⟨ha,he⟩ := mem_filter.mp ha
        exact ⟨(hc A ha).2.2,(hc A ha).1.2 _ he⟩)
  have hh := ((card_le_card hs).trans card_biUnion_le).trans (sum_le_sum ht)
  rw [sum_const,smul_eq_mul,show E.card = (2*(d+6)+1)^2*3 by
    simp [E,card_square]] at hh
  apply le_trans (b := ((2*((d:ℝ)+6)+1)^2*3)*(2*4096^d)) (by exact_mod_cast hh)
  have h₁ : (d:ℝ)+1 ≤ 2^d := by exact_mod_cast Nat.lt_two_pow_self (n := d)
  have h₂ : 2*((d:ℝ)+6)+1 ≤ 13*2^d := by linarith [Nat.cast_nonneg (α := ℝ) d]
  grw [h₂]
  rw [mul_pow,← pow_mul,mul_comm d 2,pow_mul,show (16384:ℝ) = 2^2*4096 by norm_num,
    mul_pow]
  exact le_of_eq (by ring)

def clusters (n : ℕ) := parts (edges (domain n))
def rules (h : Warm w β r L) := localRule h.p.hw h.p.hb h.thin

lemma weighted_sum (h : Warm w β r L) (m : ℕ) (S : Finset SetE)
    (hs : ∀ A ∈ S, Connected A ∧ m ≤ A.card) :
    ∀ i : Index n, (∑ A ∈ S with i ∈ neighborhood n A, weight w β L A.card) ≤
      1/4*(1/2)^m := by
  intro i
  let D := S.filter fun A => i ∈ neighborhood n A
  have hm : (D : Set SetE).MapsTo Finset.card (range (S.sup Finset.card + 1)) := by
    intro A ha
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := Finset.card) (mem_filter.mp ha).1))
  change (∑ A ∈ D, weight w β L A.card) ≤ _
  rw [← sum_fiberwise_of_maps_to hm]
  apply le_trans (b := ∑ d ∈ range (S.sup Finset.card+1),
    (1/8:ℝ)*(1/2)^m*(1/2)^d)
  · apply sum_le_sum
    intro d _
    let I := D.filter fun A => A.card = d
    have hc (A) (ha : A ∈ I) : Connected A ∧ i ∈ neighborhood n A ∧ A.card = d := by
      obtain ⟨he,hd⟩ := mem_filter.mp ha
      exact ⟨(hs _ (mem_filter.mp he).1).1,(mem_filter.mp he).2,hd⟩
    change (∑ A ∈ I, weight w β L A.card) ≤ _
    rcases I.eq_empty_or_nonempty with he|⟨A,ha⟩
    · rw [he,sum_empty]; positivity
    have hd := (hc _ ha).2.2
    have hd' : m ≤ d := hd ▸ (hs A (mem_filter.mp (mem_filter.mp ha).1).1).2
    have hp : 1 ≤ d := hd ▸ card_pos.mpr (hc _ ha).1.1
    rw [sum_congr rfl (g := fun _ => weight w β L d) (fun B hb => by rw [(hc B hb).2.2]),
      sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_left (weight_bound h hp) (by positivity : 0 ≤ (I.card:ℝ))).trans
    grw [count_at i I d hc]
    rw [mul_mul_mul_comm,← mul_pow,show (16384:ℝ)*(1/65536) = 1/2*(1/2) by norm_num,mul_pow]
    have ht := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hd'
    rw [← mul_assoc]
    gcongr
    norm_num
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)).trans_eq
  ring

lemma tail_budget (h : Warm w β r L) (n m : ℕ) (S : Finset SetE)
    (hs : ∀ A ∈ S, Connected A ∧ m ≤ A.card) :
    LocalRule.budget S (rules h n) (1/4*(1/2)^m) := by
  intro i
  have hh := weighted_sum h m S hs i
  rw [sum_filter] at hh
  refine le_trans (sum_le_sum fun A _ => ?_) hh
  have he : (rules h n A).support = neighborhood n A := rfl
  have ht : (rules h n A).weight = weight w β L A.card := rfl
  by_cases hm : i ∈ neighborhood n A
  · rw [ite_eq_left (show i ∈ (rules h n A).support by rwa [he]),ite_eq_left hm,ht]
  · rw [ite_eq_right (show i ∉ (rules h n A).support by rwa [he]),ite_eq_right hm]

lemma all_budget (h : Warm w β r L) (n : ℕ) :
    LocalRule.budget (clusters n) (rules h n) (1/4) := by
  simpa using tail_budget h n 0 (clusters n) (fun _ ha => ⟨(part_mem.mp ha).2,Nat.zero_le _⟩)

def model (h : Warm w β r L) (n : ℕ) : Potential h.p n where
  F := LocalRule.jet (clusters n) (rules h n)
  U := LocalRule.matrix (clusters n) (rules h n)
  B := ∑ A ∈ clusters n, (rules h n A).weight
  C := 1/4
  regular := LocalRule.regular (all_budget h n)
  hess := LocalRule.hessian (all_budget h n)
  eval := potential_eval h.p h.thin n

end Melting.Fine.Scalar.Gas

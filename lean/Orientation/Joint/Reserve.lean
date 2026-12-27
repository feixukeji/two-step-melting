import Orientation.Joint.Halos

/-! Pay for a replacement by the reserve attached to its center. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Orientation.Joint

def reserve := 5000 * growth^2
lemma reserve_pos : 0 < reserve := by unfold reserve; have := growth_pos; positivity
def touches (b c : Block) := dist (site c) (site b) ≤ 4 * size b + 8 * size c
def affects (b : Block) (e : Edge) := dist e.1 (site b) ≤ 6 * size b

variable {k : ℕ} {B P : Finset Block} {F : Finset Face} {b c : Block}

lemma tiny (hk : wide k) (hs : separated k B) (hr : ∀ i ∈ B, sound F i)
    (hb : b ∈ B) (hc : c ∈ B) (hn : b ≠ c) (hl : level c.S ≤ level b.S)
    (ht : touches b c) : 64 * size c ≤ size b := by
  have h := gap hk hs hb hc hn hl (hr _ hb).root_mem (hr _ hc).root_mem
  change 10000 * size c < dist (site b) (site c) at h
  rw [dist_comm] at h
  unfold touches at ht
  linarith [size_pos c]

lemma children (hk : wide k) (hs : separated k B) (hr : ∀ i ∈ B, sound F i)
    (hb : b ∈ B) (hp : P ⊆ B) (hn : b ∉ P) (hl : ∀ i ∈ P, level i.S ≤ level b.S) :
    growth^2 * (∑ i ∈ P.filter (touches b), size i ^ 2) ≤ size b ^ 2 / 2 := by
  have h (i : Block) (hi : i ∈ P.filter (touches b)) : dist (site i) (root b).1 ≤
      ((20*sizeN b:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    have hh := (mem_filter.mp hi).2
    unfold touches at hh
    change _ ≤ 20 * size b
    change dist (site i) (site b) ≤ _
    linarith [size_mono (hl i (mem_filter.mp hi).1),size_pos b]
  have hh := halo_sum hs hr ((filter_subset _ _).trans hp) (root b) _ h (by
    intro i hi
    obtain ⟨hi',_⟩ := mem_filter.mp hi
    apply le_trans _ (h i hi)
    rw [site,dist_comm]
    exact (separation_dist hs hb (hp hi') (fun he => hn (he.symm ▸ hi')) (hl i hi')
      (hr _ hb).root_mem (hr _ (hp hi')).root_mem).le)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hh
  apply (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hp' : 1000000 * growth ≤ (2:ℝ)^k := by unfold wide at hk; linarith
  have hx := pow_le_pow_left₀ (mul_nonneg (by norm_num) growth_pos.le) hp' 2
  change growth^2 * (42000*(20*size b)^2) ≤ _
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg (size b)),
    sq_nonneg (growth * size b)]

lemma affected_card (D : Finset Edge) (b : Block) :
    ((D.filter (affects b)).card:ℝ) ≤ 2000 * size b ^ 2 := by
  let U := box (site b) (6*sizeN b) ×ˢ (univ : Finset (Fin 3))
  have hs : D.filter (affects b) ⊆ U := by
    intro e he
    have h : dist e.1 (site b) ≤ ((6*sizeN b:ℕ):ℝ) := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat,affects,size] using (mem_filter.mp he).2
    rw [← sep_dist (e.1,true) (site b,true)] at h
    have ht : sep (e.1,true) (site b,true) ≤ 6*sizeN b := by exact_mod_cast h
    simp only [sep_le,boxDist,abs_eq_max_neg] at ht
    simp [U,box]
    omega
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  rw [show U.card = (4*(6*sizeN b)+1)^2*3 by simp [U,box_card]]
  push_cast
  have hg := size_ge b
  unfold size at *
  nlinarith [sq_nonneg ((sizeN b:ℝ)-8)]

def renewed {ι : Type} (f : ι → ℝ) (p : ι → Prop) (L : ℝ) (i : ι) :=
  if p i then growth * L else f i

def account (D : Finset Edge) (P : Finset Block) (h : Edge → ℝ) (H : Block → ℝ) :=
  (∑ e ∈ D, h e ^ 2) + reserve * ∑ i ∈ P, size i ^ 2 * H i ^ 2

lemma account_step (hk : wide k) (hs : separated k B) (hr : ∀ i ∈ B, sound F i)
    (hb : b ∈ B) (hp : P ⊆ B) (hn : b ∉ P) (hl : ∀ i ∈ P, level i.S ≤ level b.S)
    (D : Finset Edge) (h : Edge → ℝ) (H : Block → ℝ) :
    account D P (renewed h (affects b) (H b)) (renewed H (touches b) (H b)) ≤
      account D (insert b P) h H := by
  have hh : ∑ e ∈ D, renewed h (affects b) (H b) e ^ 2 ≤
      (∑ e ∈ D, h e ^ 2) + 2000 * size b ^ 2 * (growth * H b)^2 := by
    apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_right (affected_card D b)
      (sq_nonneg _)) _)
    rw [← nsmul_eq_mul,← sum_const, sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro e _
    unfold renewed
    split <;> simp [sq_nonneg]
  have hH : ∑ i ∈ P, size i ^ 2 * renewed H (touches b) (H b) i ^ 2 ≤
      (∑ i ∈ P, size i ^ 2 * H i ^ 2) + size b ^ 2 / 2 * H b ^ 2 := by
    apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_right (children hk hs hr hb hp hn hl)
      (sq_nonneg _)) _)
    rw [mul_sum,sum_mul,sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    unfold renewed
    split
    · rw [mul_pow]
      linarith only [mul_nonneg (sq_nonneg (size i)) (sq_nonneg (H i))]
    · simp
  rw [account,account,sum_insert hn]
  apply (add_le_add hh (mul_le_mul_of_nonneg_left hH reserve_pos.le)).trans
  unfold reserve
  linarith only [sq_nonneg (size b * H b * growth)]

end Orientation.Joint

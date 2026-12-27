import Melting.Lower.Separation
import Melting.Lower.Regular

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

open Orientation.Joint (sep_dist sep sep_self sep_comm sep_le sep_tri fits fits_some level fits_level level_le level_mono
  stop stop_mono level_stop near near_union near_self near_of_level linked spaced net number net_subset net_spaced
  le_number number_le number_anti net_covers number_pos tile_count budget total budget_mono budget_le budget_ge
  rectangles level_total innerR outerR annulus good innerSet radii net_far good_count inner_level)


def root (b : Block) : Face := if h : b.S.Nonempty then h.choose else (0,true)
def site (b : Block) : T := (root b).1

def bare (b : Block) : ℝ := 8 * 2^level b.S
variable {F : Finset Face} {B P : Finset Block} {b c : Block} {k : ℕ}

lemma sound.root_mem (h : sound F b) : root b ∈ b.S := by
  rw [root,dite_eq_left h.1]
  exact h.1.choose_spec

lemma separation_dist (hs : separated k B) (hb : b ∈ B) (hc : c ∈ B)
    (hn : b ≠ c) (hl : level c.S ≤ level b.S) {f g : Face} (hf : f ∈ b.S) (hg : g ∈ c.S) :
    (2:ℝ)^stop k c.S < dist f.1 g.1 := by
  have h := hs b hb c hc hn
  rw [min_eq_right (by unfold stop; omega)] at h
  rw [← sep_dist]
  exact_mod_cast (show 2^stop k c.S < sep f g from lt_of_not_ge fun h' => h ⟨f,hf,g,hg,h'⟩)

private lemma halo_scale (hs : separated k B) (hr : ∀ b ∈ B, sound F b)
    (hp : P ⊆ B) (p : Face) (R j : ℕ) (hj : ∀ b ∈ P, level b.S = j)
    (hd : ∀ b ∈ P, sep (root b) p ≤ R) (hle : ∀ b ∈ P, 2^stop k b.S ≤ R) :
    ∑ b ∈ P, bare b ^ 2 ≤ 21000 * (R:ℝ)^2 / ((2:ℝ)^k)^2 * (1/2:ℝ)^j := by
  by_cases hn : P.Nonempty
  · let r := 2^(k+j+j/2)
    have he (b : Block) (hb : b ∈ P) : 2^stop k b.S = r := by rw [stop,hj b hb]
    obtain ⟨x,hx⟩ := hn
    have h₁ : r ≤ R := (he x hx).symm.le.trans (hle x hx)
    have h₂ : 1 ≤ r := by unfold r; exact Nat.one_le_pow _ _ (by decide)
    have ht : P.card * (r+1)^2 ≤ 1 * ((4*(R+r)+1)^2*2) := by
      have ha := tile_count P root {p} r R (fun b hb c hc hne _ => by
        have hh := hs b (hp hb) c (hp hc) hne
        rw [stop,stop,hj b hb,hj c hc,min_self] at hh
        exact lt_of_not_ge fun h => hh ⟨_,(hr _ (hp hb)).root_mem,_,(hr _ (hp hc)).root_mem,h⟩)
        (fun b hb => ⟨p,mem_singleton_self _,hd b hb⟩)
      simpa only [card_singleton] using ha
    have hcard : P.card * r^2 ≤ 162*R^2 := by
      apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ r) 2)).trans
      apply ht.trans
      nlinarith [Nat.pow_le_pow_left (show 4*(R+r)+1 ≤ 9*R by omega) 2]
    have hcost : (P.card:ℝ) * ((2:ℝ)^(k+j+j/2))^2 ≤ 162*(R:ℝ)^2 := by
      exact_mod_cast hcard
    have hx' : (2:ℝ)^j ≤ 2*((2:ℝ)^(j/2))^2 := by
      rw [← pow_mul,← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [sum_congr rfl (g := fun _ => (8*(2:ℝ)^j)^2) (by
      intro b hb; rw [bare,hj b hb]),sum_const,nsmul_eq_mul,one_div,inv_pow]
    rw [pow_add,pow_add] at hcost
    field_simp
    linarith only [hcost,mul_le_mul_of_nonneg_left hx'
      (by positivity : 0 ≤ (P.card:ℝ) * ((2:ℝ)^k)^2 * ((2:ℝ)^j)^2),
      sq_nonneg (R:ℝ)]
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]; positivity

private theorem bare_sum (hs : separated k B) (hr : ∀ b ∈ B, sound F b)
    (hp : P ⊆ B) (p : Face) (R : ℕ)
    (hd : ∀ b ∈ P, dist (site b) p.1 ≤ R) (hle : ∀ b ∈ P, (2:ℝ)^stop k b.S ≤ R) :
    ∑ b ∈ P, bare b ^ 2 ≤ 42000 * (R:ℝ)^2 / ((2:ℝ)^k)^2 := by
  let j := fun b : Block => level b.S
  have hm : (P : Set Block).MapsTo j (P.image j) := fun b hb => mem_image_of_mem j hb
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ i ∈ P.image j, 21000 * (R:ℝ)^2 / ((2:ℝ)^k)^2 * (1/2:ℝ)^i := by
      apply sum_le_sum
      intro i _
      apply halo_scale hs hr ((filter_subset _ _).trans hp) p R i (fun _ h => (mem_filter.mp h).2)
      · intro b hb
        have h := hd b (mem_filter.mp hb).1
        rw [site,← sep_dist] at h
        exact_mod_cast h
      · intro b hb
        exact_mod_cast hle b (mem_filter.mp hb).1
    _ ≤ _ := by
      rw [← mul_sum]
      have hh := summable_geometric_two.sum_le_tsum (P.image j) (fun _ _ => by positivity)
      rw [tsum_geometric_two] at hh
      apply (mul_le_mul_of_nonneg_left hh (by positivity :
        0 ≤ 21000 * (R:ℝ)^2 / ((2:ℝ)^k)^2)).trans_eq
      ring


open Orientation.Joint (Jet Slope times affineJet growth growth_pos sep_dist cutoff cutoff_one cutoff_zero
  cutoff_band cutConstant cut_pos Band SmoothOn times_one times_zero err bound_add bound_mul
  fieldOf stressOf onSlope potentialOf stress_flat field_flat stress_bound corners inner_ge inner_ge_real
  jetBound jetBound_pos regionEdges mem_region region_card renewed reserve reserve_pos)
variable [d₀ : Regime]
def sizeN (b : Block) := 2^d₀.shift * (8 * 2^level b.S)
def size (b : Block) : ℝ := sizeN b
def wide (k : ℕ) := 1000000 * (1+growth) ≤ (2:ℝ)^k / r₀
lemma wide_add {k : ℕ} (h : Orientation.Joint.wide k) : wide (k+d₀.shift) := by
  rw [wide,pow_add,r₀,mul_div_cancel_right₀ _ (by positivity)]
  exact h
lemma size_eq (b : Block) : size b = r₀ * bare b := by simp [size,sizeN,r₀,bare]
lemma size_base (b : Block) : 8 * (2:ℝ)^level b.S ≤ size b := by
  rw [size_eq]
  exact le_mul_of_one_le_left (by positivity) r₀_ge
lemma size_ge (b : Block) : 8 ≤ size b := by
  apply le_trans _ (size_base b)
  linarith [one_le_pow₀ (n := level b.S) (by norm_num : (1:ℝ) ≤ 2)]
lemma size_scale (b : Block) : r₀ ≤ size b := by
  rw [size_eq]
  apply le_mul_of_one_le_right r₀_pos.le
  unfold bare
  linarith [one_le_pow₀ (n := level b.S) (by norm_num : (1:ℝ) ≤ 2)]
lemma size_pos (b : Block) : 0 < size b := r₀_pos.trans_le (size_scale b)
lemma size_mono {b c : Block} (h : level b.S ≤ level c.S) : size b ≤ size c := by
  rw [size_eq,size_eq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by norm_num)) r₀_pos.le

lemma sound.diameter (hb : sound F b) {f : Face} (hf : f ∈ b.S) :
    8 * dist f.1 (site b) ≤ size b := by
  apply le_trans _ (size_base _)
  rw [site,← sep_dist]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast fits_level b.S f hf _ hb.root_mem)
    (by norm_num)

lemma gap (hk : wide k) (hs : separated k B) (hb : b ∈ B) (hc : c ∈ B)
    (hn : b ≠ c) (hl : level c.S ≤ level b.S) {f g : Face} (hf : f ∈ b.S) (hg : g ∈ c.S) :
    10000 * size c < dist f.1 g.1 := by
  have hh := separation_dist hs hb hc hn hl hf hg
  have h₁ : 80000*r₀ ≤ (2:ℝ)^k := by
    apply (le_div_iff₀ r₀_pos).mp
    unfold wide at hk
    linarith [growth_pos]
  have h₂ : (2:ℝ)^(k+level c.S) ≤ 2^stop k c.S :=
    pow_le_pow_right₀ (by norm_num) (by unfold stop; omega)
  rw [pow_add] at h₂
  rw [size_eq,bare]
  linarith only [hh,h₂,mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (2:ℝ)^level c.S)]


theorem halo_sum (hs : separated k B) (hr : ∀ b ∈ B, sound F b)
    (hp : P ⊆ B) (p : Face) (R : ℕ)
    (hd : ∀ b ∈ P, dist (site b) p.1 ≤ R) (hle : ∀ b ∈ P, (2:ℝ)^stop k b.S ≤ R) :
    ∑ b ∈ P, size b ^ 2 ≤ 42000 * (R:ℝ)^2 / ((2:ℝ)^k / r₀)^2 := by
  simp only [size_eq,mul_pow,← mul_sum]
  apply (mul_le_mul_of_nonneg_left (bare_sum hs hr hp p R hd hle) (sq_nonneg r₀)).trans_eq
  have := r₀_pos
  field_simp

def touches (b c : Block) := dist (site c) (site b) ≤ 4 * size b + 8 * size c
def affects (b : Block) (e : Edge) := dist e.1 (site b) ≤ 6 * size b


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
  have := r₀_pos
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hp' : 1000000 * growth ≤ (2:ℝ)^k / r₀ := by unfold wide at hk; linarith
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
end Melting.Lower

import Orientation.Joint.Replace

/-! The center of every parent belongs to the support of its cluster.
Consequently, for every occupied smaller scale its separation radius
already fits in the search region. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Orientation.Joint

def root (b : Block) : Face := if h : b.S.Nonempty then h.choose else (0,true)
def site (b : Block) : T := (root b).1
def sizeN (b : Block) := 8 * 2^level b.S
def size (b : Block) : ℝ := sizeN b
def wide (k : ℕ) := 1000000 * (1+growth) ≤ (2:ℝ)^k

lemma exists_wide : ∃ k, wide k := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1000000 * (1+growth)) (show (1:ℝ) < 2 by norm_num)
  exact ⟨k,hk.le⟩

lemma size_eq (b : Block) : size b = 8 * (2:ℝ)^level b.S := by simp [size,sizeN]
lemma size_ge (b : Block) : 8 ≤ size b := by
  rw [size_eq]
  linarith [one_le_pow₀ (n := level b.S) (by norm_num : (1:ℝ) ≤ 2)]
lemma size_pos (b : Block) : 0 < size b := by linarith [size_ge b]
lemma size_mono {b c : Block} (h : level b.S ≤ level c.S) : size b ≤ size c := by
  rw [size_eq,size_eq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by norm_num)

variable {F : Finset Face} {B P : Finset Block} {b c : Block} {k : ℕ}

lemma sound.root_mem (h : sound F b) : root b ∈ b.S := by
  rw [root,dite_eq_left h.1]
  exact h.1.choose_spec

lemma sound.diameter (hb : sound F b) {f : Face} (hf : f ∈ b.S) :
    8 * dist f.1 (site b) ≤ size b := by
  rw [site,← sep_dist,size_eq]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast fits_level b.S f hf _ hb.root_mem)
    (by norm_num)

lemma separation_dist (hs : separated k B) (hb : b ∈ B) (hc : c ∈ B)
    (hn : b ≠ c) (hl : level c.S ≤ level b.S) {f g : Face} (hf : f ∈ b.S) (hg : g ∈ c.S) :
    (2:ℝ)^stop k c.S < dist f.1 g.1 := by
  have h := hs b hb c hc hn
  rw [min_eq_right (by unfold stop; omega)] at h
  rw [← sep_dist]
  exact_mod_cast (show 2^stop k c.S < sep f g from lt_of_not_ge fun h' => h ⟨f,hf,g,hg,h'⟩)

lemma gap (hk : wide k) (hs : separated k B) (hb : b ∈ B) (hc : c ∈ B)
    (hn : b ≠ c) (hl : level c.S ≤ level b.S) {f g : Face} (hf : f ∈ b.S) (hg : g ∈ c.S) :
    10000 * size c < dist f.1 g.1 := by
  have hh := separation_dist hs hb hc hn hl hf hg
  have h₁ : 80000 ≤ (2:ℝ)^k := by unfold wide at hk; linarith [growth_pos]
  have h₂ : (2:ℝ)^(k+level c.S) ≤ 2^stop k c.S :=
    pow_le_pow_right₀ (by norm_num) (by unfold stop; omega)
  rw [pow_add] at h₂
  rw [size_eq]
  linarith only [hh,h₂,mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (2:ℝ)^level c.S)]

private lemma halo_scale (hs : separated k B) (hr : ∀ b ∈ B, sound F b)
    (hp : P ⊆ B) (p : Face) (R j : ℕ) (hj : ∀ b ∈ P, level b.S = j)
    (hd : ∀ b ∈ P, sep (root b) p ≤ R) (hle : ∀ b ∈ P, 2^stop k b.S ≤ R) :
    ∑ b ∈ P, size b ^ 2 ≤ 21000 * (R:ℝ)^2 / ((2:ℝ)^k)^2 * (1/2:ℝ)^j := by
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
      intro b hb; rw [size_eq,hj b hb]),sum_const,nsmul_eq_mul,one_div,inv_pow]
    rw [pow_add,pow_add] at hcost
    field_simp
    linarith only [hcost,mul_le_mul_of_nonneg_left hx'
      (by positivity : 0 ≤ (P.card:ℝ) * ((2:ℝ)^k)^2 * ((2:ℝ)^j)^2),
      sq_nonneg (R:ℝ)]
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]; positivity

theorem halo_sum (hs : separated k B) (hr : ∀ b ∈ B, sound F b)
    (hp : P ⊆ B) (p : Face) (R : ℕ)
    (hd : ∀ b ∈ P, dist (site b) p.1 ≤ R) (hle : ∀ b ∈ P, (2:ℝ)^stop k b.S ≤ R) :
    ∑ b ∈ P, size b ^ 2 ≤ 42000 * (R:ℝ)^2 / ((2:ℝ)^k)^2 := by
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

end Orientation.Joint

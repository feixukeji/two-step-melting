import Orientation.Joint.StressCost

/-! Geometric constraints on one selected test. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Orientation.Joint

def chosen (k : ℕ) (b : Block) (t : ℕ) (p : Face) :=
  12*t+10 ≤ level b.S ∧ p ∈ good b.S k t

def obstacles (B : Finset Block) (b : Block) (t : ℕ) (p : Face) :=
  B.filter fun c => b ≠ c ∧ level c.S ≤ level b.S ∧ dist (site c) p.1 ≤ 24 * innerR t

def testShape (B : Finset Block) (b : Block) (t : ℕ) (p : Face) (l : Slope) (w : Jet) :=
  patched (obstacles B b t p) w ∧
    (∀ x, dist x p.1 ≤ 6*innerR t → w x = affineJet p.1 0 l x) ∧
    (∀ x, 18*innerR t ≤ dist x p.1 → w x = 0)

def ringEdges (p : Face) (t : ℕ) (w : Jet) :=
  (regionEdges p.1 (innerR t)).filter fun e => stressOf w e ≠ 0

variable {k t : ℕ} {B : Finset Block} {F : Finset Face} {b c : Block} {p q : Face}
  {l : Slope} {w : Jet} {e : Edge}

lemma inner_ge (t : ℕ) : 1 ≤ innerR t := Nat.one_le_pow _ _ (by decide)
lemma inner_ge_real (t : ℕ) : (1:ℝ) ≤ innerR t := by exact_mod_cast inner_ge t

lemma chosen.mem (h : chosen k b t p) : p ∈ b.S := net_subset _ _ (mem_filter.mp h.2).1

lemma chosen.small (h : chosen k b t p) : 8192 * (innerR t : ℝ) ≤ size b := by
  have he := Nat.pow_le_pow_right (n := 2) (by decide) h.1
  rw [pow_add] at he
  have hh : 8192 * innerR t ≤ sizeN b := by unfold innerR sizeN; omega
  unfold size; exact_mod_cast hh

lemma obstructed (hk : wide k) (hs : separated k B) (hb : b ∈ B) (hc : c ∈ B)
    (hn : b ≠ c) (hr : sound F c) (h : chosen k b t p) (hq : q ∈ c.S)
    (hd : dist q.1 p.1 ≤ 22*innerR t) : c ∈ obstacles B b t p := by
  have hl : level c.S ≤ level b.S := by
    by_contra! he
    have hh := gap hk hs hc hb hn.symm he.le hq h.mem
    linarith [h.small,inner_ge_real t]
  have hh := gap hk hs hb hc hn hl h.mem hq
  rw [dist_comm] at hh
  refine mem_filter.mpr ⟨hc,hn,hl,?_⟩
  linarith [hr.diameter hq,dist_triangle_left (site c) p.1 q.1,inner_ge_real t]

def stressConstant := 3000 * jetBound
lemma stressConstant_pos : 0 < stressConstant := mul_pos (by norm_num) jetBound_pos

lemma make_test (hk : wide k) (hs : separated k B) (hr : ∀ i ∈ B, sound F i)
    (hb : b ∈ B) (h : chosen k b t p) (l : Slope) (hg : ∀ x, |l x| ≤ 2*‖x‖) :
    ∃ w : Jet, testShape B b t p l w ∧
      ∑ e ∈ ringEdges p t w, stressOf w e ^ 2 ≤ stressConstant := by
  let P := obstacles B b t p
  have hd (c : Block) (hc : c ∈ P) := (mem_filter.mp hc).2.2.2
  have hp : P ⊆ B := filter_subset _ _
  have hl (c : Block) (hc : c ∈ P) : (2:ℝ)^stop k c.S ≤ 24 * innerR t := by
    obtain ⟨hc',hn,hlev,h'⟩ := mem_filter.mp hc
    have hh := separation_dist hs hb hc' hn hlev h.mem (hr _ hc').root_mem
    rw [dist_comm] at hh
    exact hh.le.trans h'
  have ht (c : Block) (hc : c ∈ P) : 100 * size c ≤ innerR t := by
    obtain ⟨hc',hn,hlev,h'⟩ := mem_filter.mp hc
    have hh := gap hk hs hb hc' hn hlev h.mem (hr _ hc').root_mem
    rw [dist_comm] at hh
    change 10000 * size c < dist (site c) p.1 at hh
    linarith [size_pos c]
  obtain ⟨w,hw,hi,ho,g,hg',hcost⟩ :=
    build_jet hk hs hr p _ (inner_ge t) P hp hd hl ht l hg
  refine ⟨w,⟨hw,hi,ho⟩,?_⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
  apply le_trans _ (mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ) ≤ 3000))
  rw [mul_sum]
  exact sum_le_sum fun e he => stress_bound (hg' e he)

lemma testShape.ring (h : testShape B b t p l w) (hn : stressOf w e ≠ 0) :
    4*innerR t ≤ dist e.1 p.1 ∧ dist e.1 p.1 ≤ 20*innerR t := by
  constructor
  · by_contra! hd
    exact hn (stress_flat (flat_affine p.1 0 l) (fun x hx => h.2.1 x (by
      linarith [dist_triangle x e.1 p.1,inner_ge_real t])))
  · by_contra! hd
    exact hn (stress_flat flat_zero (fun x hx => h.2.2 x (by
      linarith [dist_triangle_left e.1 p.1 x,inner_ge_real t])))

lemma testShape.support (h : testShape B b t p l w) (he : e ∉ ringEdges p t w) :
    stressOf w e = 0 := by
  by_contra hn
  exact he (mem_filter.mpr ⟨mem_region.mpr (h.ring hn).2,hn⟩)

lemma testShape.avoids (h : testShape B b t p l w)
    (hc : c ∈ obstacles B b t p) (he : dist e.1 (site c) ≤ size c / 2) :
    stressOf w e = 0 := by
  obtain ⟨v,hv,hh⟩ := h.1 c hc
  exact stress_flat hv fun x hx => hh x (by linarith [dist_triangle x e.1 (site c),size_ge c])

end Orientation.Joint

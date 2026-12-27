import Melting.Lower.Patch

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

open Orientation.Joint (sep sep_self sep_comm sep_le sep_tri fits fits_some level fits_level level_le level_mono
  stop stop_mono level_stop near near_union near_self near_of_level linked spaced net number net_subset net_spaced
  le_number number_le number_anti net_covers number_pos tile_count budget total budget_mono budget_le budget_ge
  rectangles level_total innerR outerR annulus good innerSet radii net_far good_count inner_level)
open Orientation.Joint (Jet Slope times affineJet growth growth_pos sep_dist cutoff cutoff_one cutoff_zero
  cutoff_band cutConstant cut_pos Band SmoothOn times_one times_zero err bound_add bound_mul
  fieldOf stressOf onSlope potentialOf stress_flat field_flat stress_bound corners inner_ge inner_ge_real
  jetBound jetBound_pos regionEdges mem_region region_card renewed reserve reserve_pos)
variable [d₀ : Regime]
def active (w : Jet) (e : Edge) :=
  stressOf w e ≠ 0 ∨ (d₀.scalar = true ∧ ∃ a, fieldOf w (e.1,a) ≠ 0)

lemma quiet {w v : Jet} {e : Edge} (hv : flat v)
    (hh : ∀ x, dist x e.1 ≤ 2 → w x = v x) : ¬active w e := by
  rintro (h|⟨hm,a,h⟩)
  · exact h (stress_flat hv.affine hh)
  · apply h
    rw [field_flat hv.affine (fun x hx => hh x (hx.trans (by norm_num))),hv.const hm]
    simp [onSlope,planeGrad,J]
def chosen (k : ℕ) (b : Block) (t : ℕ) (p : Face) :=
  12*t+10 ≤ level b.S ∧ p ∈ good b.S k t ∧ d₀.shift ≤ t

def obstacles (B : Finset Block) (b : Block) (t : ℕ) (p : Face) :=
  B.filter fun c => b ≠ c ∧ level c.S ≤ level b.S ∧ dist (site c) p.1 ≤ 24 * innerR t

def testShape (B : Finset Block) (b : Block) (t : ℕ) (p : Face) (l : Option Slope) (w : Jet) :=
  patched (obstacles B b t p) w ∧ GoodCore l ∧
    (∀ x, dist x p.1 ≤ 6*innerR t → w x = coreJet p.1 l x) ∧
    (∀ x, 18*innerR t ≤ dist x p.1 → w x = 0)

def ringEdges (p : Face) (t : ℕ) (w : Jet) :=
  (regionEdges p.1 (innerR t)).filter fun e => active w e

variable {k t : ℕ} {B : Finset Block} {F : Finset Face} {b c : Block} {p q : Face}
  {l : Option Slope} {w : Jet} {e : Edge}


lemma chosen.lower (h : chosen k b t p) : r₀ ≤ innerR t := by
  rw [r₀,innerR,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num) (by have := h.2.2; omega)
lemma chosen.mem (h : chosen k b t p) : p ∈ b.S := net_subset _ _ (mem_filter.mp h.2.1).1

lemma chosen.small (h : chosen k b t p) : 8192 * (innerR t : ℝ) ≤ size b := by
  have he := Nat.pow_le_pow_right (n := 2) (by decide) h.1
  rw [pow_add] at he
  apply le_trans _ (size_base _)
  exact_mod_cast (show 8192 * innerR t ≤ 8 * 2^level b.S by unfold innerR; omega)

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

lemma make_test (hk : wide k) (hs : separated k B) (hr : ∀ i ∈ B, sound F i)
    (hb : b ∈ B) (h : chosen k b t p) (l : Option Slope) (hg : GoodCore l) :
    ∃ w : Jet, testShape B b t p l w ∧
      ∃ g : Edge → ℝ, (∀ e ∈ ringEdges p t w, Regular e.1 2 w (g e)) ∧
      ∑ e ∈ ringEdges p t w, g e ^ 2 ≤ jetBound := by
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
    build_jet hk hs hr p _ h.lower P hp hd hl ht l hg

  exact ⟨w,⟨hw,hg,hi,ho⟩,g,fun e he => hg' e (mem_filter.mp he).1,
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans hcost⟩

lemma testShape.ring (h : testShape B b t p l w) (hn : active w e) :
    4*innerR t ≤ dist e.1 p.1 ∧ dist e.1 p.1 ≤ 20*innerR t := by
  constructor
  · by_contra! hd
    exact (quiet (e := e) (core_flat p.1 h.2.1) (fun x hx => h.2.2.1 x (by
      linarith [dist_triangle x e.1 p.1,inner_ge_real t]))) hn
  · by_contra! hd
    exact (quiet (e := e) flat_zero (fun x hx => h.2.2.2 x (by
      linarith [dist_triangle_left e.1 p.1 x,inner_ge_real t]))) hn

lemma testShape.support (h : testShape B b t p l w) (he : e ∉ ringEdges p t w) :
    ¬active w e := by
  intro hn
  exact he (mem_filter.mpr ⟨mem_region.mpr (h.ring hn).2,hn⟩)

lemma testShape.avoids (h : testShape B b t p l w)
    (hc : c ∈ obstacles B b t p) (he : dist e.1 (site c) ≤ size c / 2) :
    ¬active w e := by
  obtain ⟨v,hv,hh⟩ := h.1 c hc
  exact quiet hv fun x hx => hh x (by linarith [dist_triangle x e.1 (site c),size_ge c])


section


variable {k t u : ℕ} {B : Finset Block} {F : Finset Face} {b c : Block} {p q : Face}
  {l m : Option Slope} {w v : Jet} {e : Edge}

omit d₀ in
lemma scale_gap (htu : u < t) : 4096*(innerR u:ℝ) ≤ innerR t := by
  have hh := Nat.pow_le_pow_right (n := 2) (by decide) (show 12*u+12 ≤ 12*t by omega)
  rw [pow_add] at hh
  exact_mod_cast (show 4096 * innerR u ≤ innerR t by unfold innerR; omega)

lemma distinct_blocks (hk : wide k) (hs : separated k B)
    (hr : ∀ i ∈ B, sound F i) (hb : b ∈ B) (hc : c ∈ B)
    (hp : chosen k b t p) (hq : chosen k c u q)
    (hw : testShape B b t p l w) (hv : testShape B c u q m v)
    (he : e ∈ ringEdges p t w) (hf : e ∈ ringEdges q u v)
    (hl : level c.S ≤ level b.S) : b = c := by
  by_contra hn
  have hx := gap hk hs hb hc hn hl hp.mem hq.mem
  have h₁ := (hw.ring (mem_filter.mp he).2).2
  have h₂ := (hv.ring (mem_filter.mp hf).2).2
  have hd : dist q.1 p.1 ≤ 22*innerR t := by
    linarith only [hx,h₁,h₂,dist_triangle_left q.1 p.1 e.1,dist_comm p.1 q.1,
      hq.small,inner_ge_real u]
  have ht := obstructed hk hs hb hc hn (hr _ hc) hp hq.mem hd
  refine hw.avoids ht ?_ (mem_filter.mp he).2
  linarith only [h₂,hq.small,(hr _ hc).diameter hq.mem,dist_triangle e.1 q.1 (site c),
    size_pos c]

lemma distinct_scales (hp : chosen k b t p) (hq : chosen k b u q)
    (hw : testShape B b t p l w) (hv : testShape B b u q m v)
    (he : e ∈ ringEdges p t w) (hf : e ∈ ringEdges q u v) : t ≤ u := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := hw.ring (mem_filter.mp he).2
  have h₃ := (hv.ring (mem_filter.mp hf).2).2
  have h₄ := scale_gap h
  have hd : sep p q ≤ outerR k t := by
    have ha : 256*(innerR t:ℝ) ≤ outerR k t := by exact_mod_cast radii k t
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [sep_dist]
    linarith [dist_triangle_left p.1 q.1 e.1,inner_ge_real t]
  have hh : dist p.1 q.1 ≤ innerR t := by
    rw [← sep_dist]
    exact Nat.cast_le.mpr ((mem_filter.mp hp.2.1).2 q hq.mem hd)
  linarith [dist_triangle_right e.1 p.1 q.1,inner_ge_real t]

theorem unique_test (hk : wide k) (hs : separated k B)
    (hr : ∀ i ∈ B, sound F i) (hb : b ∈ B) (hc : c ∈ B)
    (hp : chosen k b t p) (hq : chosen k c u q)
    (hw : testShape B b t p l w) (hv : testShape B c u q m v)
    (he : e ∈ ringEdges p t w) (hf : e ∈ ringEdges q u v) :
    b = c ∧ t = u ∧ p = q := by
  have H : b = c := by
    rcases le_total (level c.S) (level b.S) with h|h
    · exact distinct_blocks hk hs hr hb hc hp hq hw hv he hf h
    · exact (distinct_blocks hk hs hr hc hb hq hp hv hw hf he h).symm
  subst c
  have ht := le_antisymm (distinct_scales hp hq hw hv he hf)
    (distinct_scales hq hp hv hw hf he)
  subst u
  refine ⟨rfl,rfl,?_⟩
  by_contra hn
  have h₁ : 4*(outerR k t:ℝ) < sep p q := by
    exact_mod_cast net_far (mem_filter.mp hp.2.1).1 (mem_filter.mp hq.2.1).1 hn
  rw [sep_dist] at h₁
  have h₂ : 256*(innerR t:ℝ) ≤ outerR k t := by exact_mod_cast radii k t
  have h₃ := (hw.ring (mem_filter.mp he).2).2
  have h₄ := (hv.ring (mem_filter.mp hf).2).2
  linarith only [h₁,h₂,h₃,h₄,dist_triangle_left p.1 q.1 e.1,inner_ge_real t]


end
end Melting.Lower

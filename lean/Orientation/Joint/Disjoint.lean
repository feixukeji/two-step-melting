import Orientation.Joint.Pairing

/-! A nonzero stress can belong to only one selected annulus. -/
noncomputable section
open Real Finset
open scoped Classical
namespace Orientation.Joint

variable {k t u : ℕ} {B : Finset Block} {F : Finset Face} {b c : Block} {p q : Face}
  {l m : Slope} {w v : Jet} {e : Edge}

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
  apply (mem_filter.mp he).2
  apply hw.avoids ht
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
    exact Nat.cast_le.mpr ((mem_filter.mp hp.2).2 q hq.mem hd)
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
    exact_mod_cast net_far (mem_filter.mp hp.2).1 (mem_filter.mp hq.2).1 hn
  rw [sep_dist] at h₁
  have h₂ : 256*(innerR t:ℝ) ≤ outerR k t := by exact_mod_cast radii k t
  have h₃ := (hw.ring (mem_filter.mp he).2).2
  have h₄ := (hv.ring (mem_filter.mp hf).2).2
  linarith only [h₁,h₂,h₃,h₄,dist_triangle_left p.1 q.1 e.1,inner_ge_real t]

end Orientation.Joint

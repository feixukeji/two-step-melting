import Orientation.Joint.Reserve

/-! An affine constraint at x is protected by agreement on each remaining
patch with center within ten of its own radii of x. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Orientation.Joint

def protectedAt (P : Finset Block) (u v : Jet) (x : T) :=
  u x = v x ∧ ∀ c ∈ P, dist x (site c) ≤ 10 * size c →
    ∀ y, dist y (site c) ≤ 4 * size c → u y = v y

def applyPatch (u : Jet) (b : Block) := replaceAt u (site b) (size b)

variable {k : ℕ} {B P : Finset Block} {F : Finset Face} {b : Block}
  {u v : Jet} {x : T}

lemma protect_new (hk : wide k) (hs : separated k B) (hr : ∀ i ∈ B, sound F i)
    (hb : b ∈ B) (hp : P ⊆ B) (hn : b ∉ P) (hl : ∀ i ∈ P, level i.S ≤ level b.S)
    (hx : dist x (site b) ≤ size b) :
    protectedAt P (applyPatch u b) (tangentJet u (site b)) x := by
  have hs' := size_pos b
  refine ⟨replace_inner hs' (by linarith),?_⟩
  intro c hc hxc y hy
  have h := gap hk hs hb (hp hc) (fun he => hn (he.symm ▸ hc)) (hl c hc)
    (hr _ hb).root_mem (hr _ (hp hc)).root_mem
  change 10000 * size c < dist (site b) (site c) at h
  apply replace_inner hs'
  linarith [dist_triangle_left (site b) (site c) x,dist_triangle_right y (site b) (site c),
    dist_comm (site b) (site c),size_pos c]

lemma protect_old (hk : wide k) (hs : separated k B) (hr : ∀ i ∈ B, sound F i)
    (hb : b ∈ B) (hp : P ⊆ B) (hn : b ∉ P) (hl : ∀ i ∈ P, level i.S ≤ level b.S)
    (hv : flat v) (hu : protectedAt (insert b P) u v x) :
    protectedAt P (applyPatch u b) v x := by
  have hs' := size_pos b
  have keep (y : T) (hy : u y = v y)
      (hh : dist y (site b) ≤ 4 * size b → dist x (site b) ≤ 10 * size b) :
      applyPatch u b y = v y := by
    rcases le_total (4 * size b) (dist y (site b)) with h|h
    · exact (replace_out hs' h).trans hy
    have he := hu.2 b (mem_insert_self _ _) (hh h) (site b) (by rw [dist_self]; positivity)
    exact replace_flat he hy hv
  refine ⟨keep x hu.1 (by intro; linarith),?_⟩
  intro c hc hxc y hy
  apply keep y (hu.2 c (mem_insert_of_mem hc) hxc y hy)
  intro hy'
  have ht : touches b c := by
    unfold touches
    linarith [dist_triangle_left (site c) (site b) y,size_pos c]
  have h := tiny hk hs hr hb (hp hc) (fun he => hn (he.symm ▸ hc)) (hl c hc) ht
  unfold touches at ht
  linarith [dist_triangle x (site c) (site b),size_pos c]

lemma patch_renew {H : ℝ} (hs : SmoothOn (site b) (8*size b) u H) (hH : 0 ≤ H)
    (z : T) (r A : ℝ) (h : SmoothOn z r u A) (p : Prop)
    (hi : p → dist z (site b) + r ≤ 8*size b)
    (ho : ¬p → 4*size b + r ≤ dist z (site b)) :
    SmoothOn z r (applyPatch u b) (if p then growth*H else A) := by
  split
  next hp =>
    apply (replace_smooth (size_pos b) hH hs).restrict _ (by intros; rfl)
    intro y hy
    linarith [dist_triangle y z (site b),hi hp]
  next hp =>
    apply h.restrict (fun _ h => h)
    intro y hy
    exact replace_out (size_pos b) (by linarith [dist_triangle z y (site b),dist_comm z y,ho hp])

lemma renew_edge {H : ℝ} (hs : SmoothOn (site b) (8*size b) u H) (hH : 0 ≤ H)
    (e : Edge) (h : Edge → ℝ) (he : SmoothOn e.1 2 u (h e)) :
    SmoothOn e.1 2 (applyPatch u b) (renewed h (affects b) H e) := by
  apply patch_renew hs hH e.1 2 _ he (affects b e)
  · intro ht; unfold affects at ht; linarith [size_ge b]
  · intro ht; unfold affects at ht; linarith [size_ge b]

lemma renew_block (hk : wide k) (hs : separated k B) (hr : ∀ i ∈ B, sound F i)
    (hb : b ∈ B) {c : Block} (hc : c ∈ B) (hn : b ≠ c) (hl : level c.S ≤ level b.S)
    (H : Block → ℝ) (hp : 0 ≤ H b)
    (hu : SmoothOn (site b) (8*size b) u (H b)) (hv : SmoothOn (site c) (8*size c) u (H c)) :
    SmoothOn (site c) (8*size c) (applyPatch u b) (renewed H (touches b) (H b) c) := by
  apply patch_renew hu hp (site c) _ _ hv (touches b c)
  · intro ht
    have h := tiny hk hs hr hb hc hn hl ht
    unfold touches at ht
    linarith [size_pos c]
  · exact fun h => le_of_not_ge h

end Orientation.Joint

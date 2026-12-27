import Melting.Lower.Halos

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
section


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

lemma patch_renew {H : ℝ} (hs : Regular (site b) (8*size b) u H) (hH : 0 ≤ H)
    (z : T) (r A : ℝ) (h : Regular z r u A) (p : Prop)
    (hi : p → dist z (site b) + r ≤ 8*size b)
    (ho : ¬p → 4*size b + r ≤ dist z (site b)) :
    Regular z r (applyPatch u b) (if p then growth*H else A) := by
  split
  next hp =>
    apply (replace_smooth (size_scale b) hH hs).restrict _ (by intros; rfl)
    intro y hy
    linarith [dist_triangle y z (site b),hi hp]
  next hp =>
    apply h.restrict (fun _ h => h)
    intro y hy
    exact replace_out (size_pos b) (by linarith [dist_triangle z y (site b),dist_comm z y,ho hp])

lemma renew_edge {H : ℝ} (hs : Regular (site b) (8*size b) u H) (hH : 0 ≤ H)
    (e : Edge) (h : Edge → ℝ) (he : Regular e.1 2 u (h e)) :
    Regular e.1 2 (applyPatch u b) (renewed h (affects b) H e) := by
  apply patch_renew hs hH e.1 2 _ he (affects b e)
  · intro ht; unfold affects at ht; linarith [size_ge b]
  · intro ht; unfold affects at ht; linarith [size_ge b]

lemma renew_block (hk : wide k) (hs : separated k B) (hr : ∀ i ∈ B, sound F i)
    (hb : b ∈ B) {c : Block} (hc : c ∈ B) (hn : b ≠ c) (hl : level c.S ≤ level b.S)
    (H : Block → ℝ) (hp : 0 ≤ H b)
    (hu : Regular (site b) (8*size b) u (H b)) (hv : Regular (site c) (8*size c) u (H c)) :
    Regular (site c) (8*size c) (applyPatch u b) (renewed H (touches b) (H b) c) := by
  apply patch_renew hu hp (site c) _ _ hv (touches b c)
  · intro ht
    have h := tiny hk hs hr hb hc hn hl ht
    unfold touches at ht
    linarith [size_pos c]
  · exact fun h => le_of_not_ge h


end


def patched (P : Finset Block) (w : Jet) :=
  ∀ b ∈ P, ∃ v : Jet, flat v ∧ ∀ x, dist x (site b) ≤ size b → w x = v x

variable {k : ℕ} {B : Finset Block} {F : Finset Face}

theorem patch_all (hk : wide k) (hs : separated k B) (hr : ∀ i ∈ B, sound F i)
    (D : Finset Edge) (P : Finset Block) (hp : P ⊆ B) (u : Jet)
    (h : Edge → ℝ) (H : Block → ℝ) (hh : ∀ i ∈ P, 0 ≤ H i)
    (he : ∀ e ∈ D, Regular e.1 2 u (h e))
    (hu : ∀ i ∈ P, Regular (site i) (8*size i) u (H i)) :
    ∃ w : Jet, patched P w ∧ (∀ v x, flat v → protectedAt P u v x → w x = v x) ∧
      ∃ g : Edge → ℝ, (∀ e ∈ D, Regular e.1 2 w (g e)) ∧
        ∑ e ∈ D, g e ^ 2 ≤ account D P h H := by
  by_cases hn : P.Nonempty
  · obtain ⟨b,hb,hl⟩ := exists_max_image P (fun i => level i.S) hn
    let Q := P.erase b
    have hq : Q ⊆ P := erase_subset _ _
    have hb' : b ∈ B := hp hb
    have hl' : ∀ i ∈ Q, level i.S ≤ level b.S := fun i hi => hl i (hq hi)
    have h₁ := hq.trans hp
    have h₂ : b ∉ Q := notMem_erase _ _
    have h₃ : insert b Q = P := insert_erase hb
    have hbudget := account_step hk hs hr hb' h₁ h₂ hl' D h H
    rw [h₃] at hbudget
    have hh' : ∀ i ∈ Q, 0 ≤ renewed H (touches b) (H b) i := by
      intro i hi
      unfold renewed
      split
      · exact mul_nonneg growth_pos.le (hh b hb)
      · exact hh i (hq hi)
    obtain ⟨w,hw,hv,g,hg,hg'⟩ := patch_all hk hs hr D Q h₁ (applyPatch u b)
      (renewed h (affects b) (H b)) (renewed H (touches b) (H b)) hh'
      (fun e hi => renew_edge (hu b hb) (hh b hb) e h (he e hi))
      (fun c hc => renew_block hk hs hr hb' (h₁ hc) (mem_erase.mp hc).1.symm
        (hl' c hc) H (hh b hb) (hu b hb) (hu c (hq hc)))
    refine ⟨w,?_,?_,g,hg,hg'.trans hbudget⟩
    · intro i hi
      by_cases h : i = b
      · subst i
        refine ⟨tangentJet u (site b),flat_tangent _ _,fun x hx => ?_⟩
        exact hv _ _ (flat_tangent _ _) (protect_new hk hs hr hb' h₁ h₂ hl' hx)
      · exact hw i (mem_erase.mpr ⟨h,hi⟩)
    · intro v x hf hx
      apply hv v x hf
      apply protect_old hk hs hr hb' h₁ h₂ hl' hf
      rwa [h₃]
  · rw [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨u,by simp [patched],fun _ _ _ hx => hx.1,h,he,by simp [account]⟩
termination_by P.card
decreasing_by exact card_erase_lt_of_mem hb

theorem build_jet (hk : wide k) (hs : separated k B) (hr : ∀ i ∈ B, sound F i)
    (p : Face) (r : ℕ) (hr' : r₀ ≤ r) (P : Finset Block) (hp : P ⊆ B)
    (hd : ∀ i ∈ P, dist (site i) p.1 ≤ 24*r)
    (hl : ∀ i ∈ P, (2:ℝ)^stop k i.S ≤ 24*r)
    (ht : ∀ i ∈ P, 100 * size i ≤ r)
    (l : Option Slope) (hg : GoodCore l) :
    ∃ w : Jet, patched P w ∧
      (∀ x, dist x p.1 ≤ 6*r → w x = coreJet p.1 l x) ∧
      (∀ x, 18*r ≤ dist x p.1 → w x = 0) ∧
      ∃ g : Edge → ℝ, (∀ e ∈ regionEdges p.1 r, Regular e.1 2 w (g e)) ∧
        ∑ e ∈ regionEdges p.1 r, g e ^ 2 ≤ jetBound := by
  have h₁ : (1:ℝ) ≤ r := r₀_ge.trans hr'
  have h₀ : (0:ℝ) < r := by linarith
  let s := 4*(r:ℝ)
  have hsp : 0 < s := by unfold s; positivity
  let L := growth/s
  have hL := div_pos growth_pos hsp
  let u := initialJet p.1 s l
  have hu := initial_smooth p.1 (show r₀ ≤ s by unfold s; linarith) l hg
  obtain ⟨w,hw,hv,g,hg',hcost⟩ := patch_all hk hs hr (regionEdges p.1 r) P hp u
    (fun _ => L) (fun _ => L) (fun _ _ => hL.le) (by
      intro e he
      apply hu.restrict _ (by intros; rfl)
      intro x hx
      rw [mem_region] at he
      unfold s
      linarith [dist_triangle x e.1 p.1]) (by
      intro i hi
      apply hu.restrict _ (by intros; rfl)
      intro x hx
      unfold s
      linarith [dist_triangle x (site i) p.1,ht i hi,hd i hi])
  have keep (v : Jet) (x : T) (hflat : flat v)
      (hu' : ∀ y, dist y x ≤ r → u y = v y) : w x = v x := by
    apply hv v x hflat
    refine ⟨hu' x (by simp),fun i hi hx y hy => hu' y ?_⟩
    linarith [dist_triangle_right y x (site i),ht i hi,size_pos i]
  refine ⟨w,hw,?_,?_,g,hg',hcost.trans ?_⟩
  · intro x hx
    apply keep _ _ (core_flat _ hg)
    intro y hy
    exact times_one (cutoff_one hsp (by unfold s; linarith [dist_triangle y x p.1]))
  · intro x hx
    apply keep 0 x flat_zero
    intro y hy
    exact times_zero (Or.inl (cutoff_zero hsp (by unfold s; linarith [dist_triangle x y p.1, dist_comm x y])))
  · have hh := halo_sum hs hr hp p (24*r) (by simpa using hd) (by simpa using hl)
    push_cast at hh
    have hh' : ∑ i ∈ P, size i ^ 2 ≤ 42000*(24*(r:ℝ))^2 :=
      hh.trans (div_le_self (by positivity) (one_le_pow₀ (by unfold wide at hk; linarith [growth_pos])))
    simp only [account,sum_const,nsmul_eq_mul,← sum_mul]
    apply (add_le_add (mul_le_mul_of_nonneg_right (region_card p.1 (by exact_mod_cast h₁)) (sq_nonneg L))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh' (sq_nonneg L)) reserve_pos.le)).trans
    have he : (r:ℝ)^2 * L^2 ≤ growth^2 := by
      unfold L s
      field_simp
      nlinarith [sq_nonneg growth]
    unfold jetBound
    linarith only [he,mul_le_mul_of_nonneg_left he reserve_pos.le]
end Melting.Lower

import Orientation.Joint.Protection

/-! Process larger patches first. All future regularity estimates and
all previously imposed affine constraints are maintained at once. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Orientation.Joint

def patched (P : Finset Block) (w : Jet) :=
  ∀ b ∈ P, ∃ v : Jet, flat v ∧ ∀ x, dist x (site b) ≤ size b → w x = v x

variable {k : ℕ} {B : Finset Block} {F : Finset Face}

theorem patch_all (hk : wide k) (hs : separated k B) (hr : ∀ i ∈ B, sound F i)
    (D : Finset Edge) (P : Finset Block) (hp : P ⊆ B) (u : Jet)
    (h : Edge → ℝ) (H : Block → ℝ) (hh : ∀ i ∈ P, 0 ≤ H i)
    (he : ∀ e ∈ D, SmoothOn e.1 2 u (h e))
    (hu : ∀ i ∈ P, SmoothOn (site i) (8*size i) u (H i)) :
    ∃ w : Jet, patched P w ∧ (∀ v x, flat v → protectedAt P u v x → w x = v x) ∧
      ∃ g : Edge → ℝ, (∀ e ∈ D, SmoothOn e.1 2 w (g e)) ∧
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
        refine ⟨tangentJet u (site b),flat_affine _ _ _,fun x hx => ?_⟩
        exact hv _ _ (flat_affine _ _ _) (protect_new hk hs hr hb' h₁ h₂ hl' hx)
      · exact hw i (mem_erase.mpr ⟨h,hi⟩)
    · intro v x hf hx
      apply hv v x hf
      apply protect_old hk hs hr hb' h₁ h₂ hl' hf
      rwa [h₃]
  · rw [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨u,by simp [patched],fun _ _ _ hx => hx.1,h,he,by simp [account]⟩
termination_by P.card
decreasing_by exact card_erase_lt_of_mem hb

def regionEdges (o : T) (r : ℕ) := box o (10*r) ×ˢ (univ : Finset (Fin 3))

lemma mem_region {o : T} {r : ℕ} {e : Edge} :
    e ∈ regionEdges o r ↔ dist e.1 o ≤ 20*r := by
  rw [← sep_dist (e.1,true) (o,true),show (20:ℝ) * r = ↑(20*r:ℕ) by push_cast; rfl,
    Nat.cast_le,sep_le]
  simp [regionEdges,boxDist,box,abs_eq_max_neg]
  omega

lemma region_card (o : T) {r : ℕ} (hr : 1 ≤ r) :
    ((regionEdges o r).card:ℝ) ≤ 5100 * (r:ℝ)^2 := by
  simp [regionEdges,box_card]
  have h : (1:ℝ) ≤ r := by exact_mod_cast hr
  nlinarith [sq_nonneg ((r:ℝ)-1)]

def jetBound := (5100 + 42000 * 24^2 * reserve) * growth^2

lemma jetBound_pos : 0 < jetBound := by
  have := reserve_pos
  have := growth_pos
  unfold jetBound
  positivity

theorem build_jet (hk : wide k) (hs : separated k B) (hr : ∀ i ∈ B, sound F i)
    (p : Face) (r : ℕ) (hr' : 1 ≤ r) (P : Finset Block) (hp : P ⊆ B)
    (hd : ∀ i ∈ P, dist (site i) p.1 ≤ 24*r)
    (hl : ∀ i ∈ P, (2:ℝ)^stop k i.S ≤ 24*r)
    (ht : ∀ i ∈ P, 100 * size i ≤ r)
    (l : Slope) (hg : ∀ x, |l x| ≤ 2*‖x‖) :
    ∃ w : Jet, patched P w ∧
      (∀ x, dist x p.1 ≤ 6*r → w x = affineJet p.1 0 l x) ∧
      (∀ x, 18*r ≤ dist x p.1 → w x = 0) ∧
      ∃ g : Edge → ℝ, (∀ e ∈ regionEdges p.1 r, SmoothOn e.1 2 w (g e)) ∧
        ∑ e ∈ regionEdges p.1 r, g e ^ 2 ≤ jetBound := by
  have h₁ : (1:ℝ) ≤ r := by exact_mod_cast hr'
  have h₀ : (0:ℝ) < r := by linarith
  let s := 4*(r:ℝ)
  have hsp : 0 < s := by unfold s; positivity
  let L := growth/s
  have hL := div_pos growth_pos hsp
  let u := initialJet p.1 s l
  have hu := initial_smooth p.1 hsp l hg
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
    apply keep _ _ (flat_affine _ _ _)
    intro y hy
    exact times_one (cutoff_one hsp (by unfold s; linarith [dist_triangle y x p.1]))
  · intro x hx
    apply keep 0 x flat_zero
    intro y hy
    exact times_zero (Or.inl (cutoff_zero hsp (by unfold s; linarith [dist_triangle x y p.1, dist_comm x y])))
  · have hh := halo_sum hs hr hp p (24*r) (by simpa using hd) (by simpa using hl)
    push_cast at hh
    have hh' : ∑ i ∈ P, size i ^ 2 ≤ 42000*(24*(r:ℝ))^2 :=
      hh.trans (div_le_self (by positivity) (one_le_pow₀ (one_le_pow₀ (by norm_num))))
    simp only [account,sum_const,nsmul_eq_mul,← sum_mul]
    apply (add_le_add (mul_le_mul_of_nonneg_right (region_card p.1 hr') (sq_nonneg L))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh' (sq_nonneg L)) reserve_pos.le)).trans
    have he : (r:ℝ)^2 * L^2 ≤ growth^2 := by
      unfold L s
      field_simp
      nlinarith [sq_nonneg growth]
    unfold jetBound
    linarith only [he,mul_le_mul_of_nonneg_left he reserve_pos.le]

end Orientation.Joint

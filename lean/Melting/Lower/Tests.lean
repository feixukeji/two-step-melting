import Melting.Lower.Geometry

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

open Orientation.Joint (sep sep_self sep_comm sep_le sep_tri fits fits_some level fits_level level_le level_mono
  stop stop_mono level_stop near near_union near_self near_of_level linked spaced net number net_subset net_spaced
  le_number number_le number_anti net_covers number_pos tile_count budget total budget_mono budget_le budget_ge
  rectangles level_total innerR outerR annulus good innerSet radii net_far good_count inner_level)
open Orientation.Joint (Jet Slope onSlope fieldOf potentialOf stressOf field_flat affineJet corners
  sep_dist inner_ge_real align jetBound unitJet)

/-- Read a cluster by an additive functional in origin coordinates. -/
def probe (F : Finset Face) (h : Face → Label →+ ℝ) : Charges →+ ℝ where
  toFun q := ∑ f ∈ F, h f (q f)
  map_zero' := by simp
  map_add' _ _ := by simp [sum_add_distrib]

def origin (v : Jet) : Label →+ ℝ where
  toFun a := dot (onSlope (v 0).2) (lat a.1) - √3 * (v 0).1 * a.2
  map_zero' := by simp [dot]
  map_add' a b := by simp [dot]; ring

lemma slope_R (l : Slope) (x : T) :
    dot (onSlope l) (lat (R x)) = √3 * l x := by
  have h : l x = x.1 * l a + x.2 * l b := by
    have he : x = x.1 • a + x.2 • b := by ext <;> simp [a,b]
    exact (congrArg l he).trans (by rw [map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul])
  rw [lat_R,h]
  simp only [onSlope,J,planeGrad,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,lat,cart]
  have ht : (√3:ℝ) ≠ 0 := by positivity
  field_simp
  ring

variable [d₀ : Regime]

def reading (w : Jet) (f : Face) : Label →+ ℝ where
  toFun a := dot (fieldOf w f) (lat (localVec f a)) - √3 * (w (base f)).1 * a.2
  map_zero' := by simp [dot]
  map_add' a b := by
    have he : localVec f (a+b) = localVec f a + localVec f b := by
      simp only [localVec,Prod.fst_add,Prod.snd_add,add_smul]
      abel
    rw [he,lat_add]; simp [dot]; ring

lemma reading_flat {v w : Jet} {f : Face} (hv : flat v)
    (he : ∀ x, dist x f.1 ≤ 1 → w x = v x) :
    reading w f = origin v := by
  have hx : dist (base f) f.1 ≤ 1 := by
    unfold base; split; simp; exact (corners _).2.1
  have ha : (v (base f)).1 = (v 0).1 + (v 0).2 (base f) := by
    simpa [Orientation.Joint.tangentJet,affineJet] using
      (congrArg Prod.fst (congrFun (hv.affine 0) (base f))).symm
  have hh : dot (onSlope (v 0).2) (lat (arm f)) = √3 * (v 0).2 (base f) := by
    unfold arm
    split
    next h => simp [hv.const h,dot]
    · exact slope_R _ _
  ext a
  change dot (fieldOf w f) (lat (localVec f a)) - √3 * (w (base f)).1 * a.2 =
    dot (onSlope (v 0).2) (lat a.1) - √3 * (v 0).1 * a.2
  rw [field_flat hv.affine he,he _ hx,ha,localVec,lat_add,lat_zsmul]
  simp only [dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hh ⊢
  linear_combination (a.2:ℝ)*hh

lemma choose_core (o : T) {a : Label} (ha : a ≠ 0) (hm : Allowed a) :
    ∃ l, GoodCore l ∧ 1 ≤ |origin (coreJet o l) a| := by
  by_cases hc : a.2 = 0
  · have h₁ : a.1 ≠ 0 := fun h => ha (Prod.ext h hc)
    obtain ⟨l,hl,he⟩ := align h₁
    refine ⟨some l,?_,?_⟩
    · rintro m h
      cases h
      exact ⟨Bool.eq_false_iff.mpr fun h => h₁ (hm h),hl⟩
    · apply le_trans _ (le_abs_self _)
      simpa [origin,coreJet,affineJet,hc] using he
  refine ⟨none,by simp [GoodCore],?_⟩
  have h₁ : (1:ℝ) ≤ |(a.2:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |a.2| by simp only [abs_eq_max_neg]; omega)
  have h₂ : 1 ≤ √3 := Real.one_le_sqrt.mpr (by norm_num)
  simpa [origin,coreJet,unitJet,onSlope,planeGrad,J,dot,abs_mul,abs_of_nonneg (sqrt_nonneg _)] using
    one_le_mul_of_one_le_of_one_le h₂ h₁

variable {k t : ℕ} {B : Finset Block} {F : Finset Face} {b c : Block} {p q : Face}
  {l : Option Slope} {w : Jet}

lemma testShape.far (h : testShape B b t p l w) (hd : 22*innerR t ≤ dist q.1 p.1) :
    reading w q = 0 := by
  rw [reading_flat flat_zero (fun x hx => h.2.2.2 x (by
    linarith [dist_triangle_left q.1 p.1 x,inner_ge_real t]))]
  ext; simp [origin,onSlope,J,planeGrad,dot]

lemma sum_support (hs : sound F b) (w : Jet) :
    probe F (reading w) b.q = ∑ f ∈ b.S, reading w f (b.q f) :=
  (sum_subset hs.2.1 fun f _ hf => by simp [hs.2.2.1 f hf]).symm

lemma own_work (hs : sound F b) (hp : chosen k b t p) (h : testShape B b t p l w) :
    probe F (reading w) b.q = origin (coreJet p.1 l) (∑ f ∈ innerSet b.S t p, b.q f) := by
  rw [sum_support hs,map_sum]
  apply Eq.trans (sum_subset (f := fun f => reading w f (b.q f))
    (show innerSet b.S t p ⊆ b.S from filter_subset _ _) ?_).symm
  · apply sum_congr rfl
    intro f hf
    have hh : dist f.1 p.1 ≤ innerR t := by
      rw [dist_comm,← sep_dist]
      exact Nat.cast_le.mpr (mem_filter.mp hf).2
    rw [reading_flat (core_flat p.1 h.2.1) (fun x hx => h.2.2.1 _ (by
      linarith [dist_triangle x f.1 p.1,inner_ge_real t]))]
  intro f hf hn
  have hh : outerR k t < sep p f := by
    by_contra! he
    exact hn (mem_filter.mpr ⟨hf,(mem_filter.mp hp.2.1).2 f hf he⟩)
  have hu : 22*(innerR t:ℝ) ≤ dist f.1 p.1 := by
    rw [dist_comm,← sep_dist]
    exact_mod_cast (show 22*innerR t ≤ sep p f by have := radii k t; omega)
  simp [h.far hu]

lemma other_work (hk : wide k) (hs : separated k B) (hb : b ∈ B) (hc : c ∈ B)
    (hn : b ≠ c) (hr : sound F c) (hz : neutral F c)
    (hp : chosen k b t p) (h : testShape B b t p l w) :
    probe F (reading w) c.q = 0 := by
  rw [sum_support hr]
  by_cases hx : c ∈ obstacles B b t p
  · obtain ⟨v,hv,h'⟩ := h.1 c hx
    have he (f : Face) (hf : f ∈ c.S) : reading w f = origin v := by
      apply reading_flat hv
      intro x hh
      apply h'
      linarith [hr.diameter hf,size_ge c,dist_triangle x f.1 (site c)]
    rw [sum_congr rfl (g := fun f => origin v (c.q f))
      (by intro f hf; rw [he f hf]),← map_sum,hr.sum,show ∑ f ∈ F, c.q f = 0 from hz,map_zero]
  · apply sum_eq_zero
    intro f hf
    have hu : 22*(innerR t:ℝ) ≤ dist f.1 p.1 :=
      le_of_not_ge fun h' => hx (obstructed hk hs hb hc hn hr hp hf h')
    simp [h.far hu]

abbrev testsPer (k : ℕ) (B : Finset Block) (b : ↥B) := count k b.val
abbrev labels (B : Finset Block) (b : ↥B) := b.val.q



def enumerate (k : ℕ) (b : Block) : Fin (count k b) ≃ ↥(selected b.S k) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

abbrev Index (k : ℕ) (B : Finset Block) := TestIndex (testsPer k B)


def scaleOf (i : Index k B) := (enumerate k i.1.val i.2).val.1
def centerOf (i : Index k B) := (enumerate k i.1.val i.2).val.2

lemma event (i : Index k B) : chosen k i.1.val (scaleOf i) (centerOf i) := by
  have h := (enumerate k i.1.val i.2).property
  obtain ⟨ht,hp⟩ := mem_sigma.mp h
  have hh : scaleOf i < level i.1.val.S / 12 := mem_range.mp (mem_sdiff.mp ht).1
  exact ⟨by omega,hp,le_of_not_gt fun h => (mem_sdiff.mp ht).2 (mem_range.mpr h)⟩

lemma event_inj {i j : Index k B} (hb : i.1.val = j.1.val)
    (ht : scaleOf i = scaleOf j) (hp : centerOf i = centerOf j) : i = j := by
  obtain ⟨b,n⟩ := i
  obtain ⟨c,m⟩ := j
  have hbc : b = c := Subtype.ext hb
  subst c
  have he : (enumerate k b.val n).val = (enumerate k b.val m).val := by
    generalize hx : (enumerate k b.val n).val = x
    generalize hy : (enumerate k b.val m).val = y
    have h₁ : x.1 = y.1 := by rw [← hx,← hy]; exact ht
    have h₂ : x.2 = y.2 := by rw [← hx,← hy]; exact hp
    cases x; cases y
    simp_all only
  have hnm := (enumerate k b.val).injective (Subtype.ext he)
  rw [hnm]


structure Tests (F : Finset Face) (B : Finset Block) (k : ℕ) where
  w : Index k B → Jet
  D : Index k B → Finset Edge
  disj : Set.PairwiseDisjoint Set.univ D
  supp : ∀ i e, e ∉ D i → ¬active (w i) e
  bound : ∀ i, ∃ g : Edge → ℝ, (∀ e ∈ D i, Regular e.1 2 (w i) (g e)) ∧
    ∑ e ∈ D i, g e ^ 2 ≤ jetBound
  own : ∀ i, 1 ≤ |probe F (reading (w i)) (labels B i.1)|
  other : ∀ i j, j ≠ i.1 → probe F (reading (w i)) (labels B j) = 0

theorem simultaneous (hk : wide k) (hs : separated k B) {u : ℝ}
    (hb : ∀ b ∈ B, terminal F u k b) : Nonempty (Tests F B k) := by
  have hr := fun b h => (hb b h).1
  have halign (i : Index k B) := choose_core (centerOf i).1
    (selected_charge (hb _ i.1.property).2.2.1 (event i).1 (event i).2.1) (by
      intro hm
      rw [Prod.fst_sum]
      exact sum_eq_zero fun f _ => (hb _ i.1.property).2.1.1 f hm)
  choose l hl ha using halign
  choose w hw hg using fun i => make_test hk hs hr i.1.property (event i) (l i) (hl i)
  refine ⟨⟨w,fun i => ringEdges (centerOf i) (scaleOf i) (w i),?_,
    fun i e he => (hw i).support he,hg,?_,?_⟩⟩
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨h₁,h₂,h₃⟩ := unique_test hk hs hr i.1.property j.1.property (event i) (event j)
      (hw i) (hw j) he hf
    exact hij (event_inj h₁ h₂ h₃)
  · intro i
    unfold labels
    rw [own_work (hr _ i.1.property) (event i) (hw i)]
    exact ha i
  · intro i j hj
    exact other_work hk hs i.1.property j.property (fun h => hj (Subtype.ext h.symm))
      (hr _ j.property) (hb _ j.property).2.2.2.1 (event i) (hw i)
end Melting.Lower

import Melting.Gamma

noncomputable section
open Orientation MeasureTheory Real
namespace Melting.Hot
open scoped Classical

variable {Λ : Region}

def rotateD (Λ : Region) : Disp Λ ≃ₗ[ℝ] Disp Λ where
  toFun u i := (-(u i).1 - 2*(u i).2,2*(u i).1 + (u i).2)
  invFun u i := (((u i).1 + 2*(u i).2)/3,(-2*(u i).1 - (u i).2)/3)
  left_inv := by intro x; ext <;> simp <;> ring
  right_inv := by intro x; ext <;> simp <;> ring
  map_add' := by intros; ext <;> simp <;> ring
  map_smul' := by intros; ext <;> simp <;> ring

def rotateInt (Λ : Region) (n : Discrete Λ) : Discrete Λ :=
  (fun e => -R (n.1 e),n.2)
def transport (Λ : Region) (z : Draw Λ) := (rotateInt Λ z.1,rotateD Λ z.2)
def smaller (Λ : Region) : Set (Draw Λ) :=
  Set.range (rotateInt Λ) ×ˢ (rotateD Λ '' cell Λ)

lemma smaller_meas (Λ : Region) : MeasurableSet (smaller Λ) := by
  exact (Set.countable_range _).measurableSet.prod
    ((rotateD Λ).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.measurableSet_image'
      (cell_measurable Λ))

lemma rotateInt_inj (Λ : Region) : Function.Injective (rotateInt Λ) := by
  intro z w h
  exact Prod.ext (funext fun i => rot_injective (neg_injective
    (congrFun (congrArg Prod.fst h) i))) (show (rotateInt Λ z).2 = (rotateInt Λ w).2 from congrArg Prod.snd h)

lemma rotateInt_range (n : Discrete Λ) :
    n ∈ Set.range (rotateInt Λ) ↔ ∀ e, residue (n.1 e) = 0 := by
  constructor
  · rintro ⟨y,rfl⟩ e; simp [rotateInt,residue_R]
  · intro h
    have he (e) : -n.1 e ∈ rot.range := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change residue _ = _
      rw [map_neg,h,neg_zero]
    choose m hm using fun e => AddMonoidHom.mem_range.mp (he e)
    exact ⟨(m,n.2),Prod.ext (funext fun e =>
      (congrArg Neg.neg (hm e)).trans (neg_neg _)) rfl⟩

lemma draw_slip (n : SiteShift Λ) (z : Draw Λ) (e) :
    (draw Λ 0 (drawGauge Λ n+z)).1.2 e =
      (zeroExtend n (head e) - zeroExtend n (tail e)) + (draw Λ 0 z).1.2 e :=
  gauge_slip n (forgetTurns Λ z) e

lemma lift_residue (hΛ : IsBox Λ) (z : Draw Λ) (hz : costQ z = 0) :
    ∃ m : SiteShift Λ, ∀ n : SiteShift Λ,
      (drawGauge Λ n + z).1 ∈ Set.range (rotateInt Λ) ↔
        ∀ i, residue (n i) = residue (m i) := by
  have hs (e) (he : e ∉ edges Λ) : (draw Λ 0 z).1.2 e = 0 := by simp [draw,fill,he]
  obtain ⟨v,⟨ho,hv⟩,hu⟩ := residue_potential hΛ _ hs ((mask_iff z).mp hz)
  choose m hm using fun i : ↥Λ => QuotientAddGroup.mk'_surjective rot.range (-v i.val)
  refine ⟨m,?_⟩
  intro n
  rw [rotateInt_range]
  have hmn (i) : residue (m i) = -v i.val := hm i
  constructor
  · intro h
    have he (e) : residue ((draw Λ 0 (drawGauge Λ n+z)).1.2 e) = 0 := by
      by_cases hi : e ∈ edges Λ
      · simpa only [draw,fill,hi,↓reduceDIte] using h ⟨e,hi⟩
      · simp [draw,fill,hi]
    have heq : (fun x => -residue (zeroExtend n x)) = v := by
      apply hu _
      refine ⟨fun i hi => by simp [zeroExtend,hi],?_⟩
      intro e
      have hh := he e
      rw [draw_slip,map_add,map_sub] at hh
      rw [eq_neg_of_add_eq_zero_right hh]; abel
    intro i
    have ht := congrFun heq i.val
    simp only [zeroExtend,i.property,↓reduceDIte] at ht
    rw [hmn,←ht,neg_neg]
  · intro h
    have he (i : T) : residue (zeroExtend n i) = -v i := by
      by_cases hi : i ∈ Λ
      · simp [zeroExtend,hi,h,hmn]
      · simp [zeroExtend,hi,ho i hi]
    intro e
    have ht := hv e.val
    simp only [draw,fill,e.property,↓reduceDIte] at ht
    change residue (zeroExtend n (head e) - zeroExtend n (tail e) + z.1.1 e) = _
    rw [map_add,map_sub,ht,he,he]; abel

def toRealShift (m : SiteShift Λ) : Disp Λ := fun i => ((m i).1,(m i).2)

lemma gamma_iff (hΛ : IsBox Λ) (z : Draw Λ) (hz : costQ z = 0) :
    ∃! n : SiteShift Λ, drawGauge Λ n + z ∈ smaller Λ := by
  obtain ⟨m,hm⟩ := lift_residue hΛ z hz
  let u := (rotateD Λ).symm (toRealShift m + z.2)
  let k : SiteShift Λ := fun i => (-⌊(u i).1⌋,-⌊(u i).2⌋)
  have hk (l : SiteShift Λ) : toRealShift l + u ∈ cell Λ ↔ l = k :=
    (and_iff_right (show True from trivial)).symm.trans (gauge_iff Λ (0,u) l)
  let N := fun l : SiteShift Λ => fun i => m i + R (l i)
  have he (l : SiteShift Λ) :
      (drawGauge Λ (N l) + z).2 = rotateD Λ (toRealShift l + u) := by
    rw [map_add,show rotateD Λ u = toRealShift m + z.2 from (rotateD Λ).apply_symm_apply _]
    change toRealShift (N l) + z.2 = _
    ext <;> simp [toRealShift,N,R,rotateD] <;> ring
  refine ⟨N k,⟨(hm _).mpr (fun i => by simp [N,residue_R]),
    ⟨_,(hk k).mpr rfl,(he k).symm⟩⟩,?_⟩
  rintro n ⟨hn,y,hy,heq⟩
  have h (i) : n i - m i ∈ rot.range := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change residue _ = _
    rw [map_sub,(hm n).mp hn,sub_self]
  choose l hl using fun i => AddMonoidHom.mem_range.mp (h i)
  have hn' : n = N l := by
    funext i; change _ = m i + rot (l i)
    rw [hl]; abel
  rw [hn',he] at heq
  have ht := (rotateD Λ).injective heq
  rw [ht] at hy
  rw [hn',(hk _).mp hy]

end Melting.Hot

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Orientation.Reciprocal
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! The sample cell is a fundamental domain for simultaneous lattice shifts.
This also supplies change of variables under real displacement translations
without choosing representatives of the slip classes. -/
noncomputable section
open MeasureTheory
open scoped Pointwise
namespace Orientation

abbrev SiteShift (Λ : Region) := ↥Λ → T

def zeroExtend {Λ : Region} {M : Type} [Zero M] (m : ↥Λ → M) (x : T) :=
  if h : x ∈ Λ then m ⟨x,h⟩ else 0

def gauge (Λ : Region) : SiteShift Λ →+ Sample Λ where
  toFun m := (fun e => zeroExtend m (head e) - zeroExtend m (tail e),
    fun x => ((m x).1,(m x).2))
  map_zero' := by ext <;> simp [zeroExtend]
  map_add' m n := by
    have h (x : T) : zeroExtend (m+n) x = zeroExtend m x + zeroExtend n x := by
      unfold zeroExtend
      split <;> simp
    apply Prod.ext
    · funext e
      simp [h]
      abel
    · funext i
      simp

def domain (Λ : Region) : Set (Sample Λ) := Set.univ ×ˢ cell Λ
abbrev ambient (Λ : Region) : Measure (Sample Λ) := Measure.count.prod volume

lemma reference_restrict (Λ : Region) : reference Λ = (ambient Λ).restrict (domain Λ) := by
  rw [domain,ambient,← Measure.prod_restrict,Measure.restrict_univ]
  rfl

lemma gauge_iff (Λ : Region) (p : Sample Λ) (m : SiteShift Λ) :
    gauge Λ m + p ∈ domain Λ ↔
      m = fun i => (-⌊(p.2 i).1⌋,-⌊(p.2 i).2⌋) := by
  change (True ∧ ∀ i, ((m i).1 + (p.2 i).1 : ℝ) ∈ Set.Ico (0:ℝ) 1 ∧
      ((m i).2 + (p.2 i).2 : ℝ) ∈ Set.Ico (0:ℝ) 1) ↔ _
  simp only [true_and,← Int.floor_eq_zero_iff,Int.floor_intCast_add,add_eq_zero_iff_eq_neg,
    funext_iff,Prod.ext_iff]

theorem sample_domain (Λ : Region) :
    IsAddFundamentalDomain (gauge Λ).range (domain Λ) (ambient Λ) := by
  apply IsAddFundamentalDomain.mk'
    ((MeasurableSet.univ.prod (cell_measurable Λ)).nullMeasurableSet)
  intro p
  let k : SiteShift Λ := fun i => (-⌊(p.2 i).1⌋,-⌊(p.2 i).2⌋)
  refine ⟨(gauge Λ).rangeRestrict k,(gauge_iff Λ p k).mpr rfl,?_⟩
  rintro ⟨g,hg⟩ h
  obtain ⟨m,rfl⟩ := AddMonoidHom.mem_range.mp hg
  have he : m = k := (gauge_iff Λ p m).mp h
  exact Subtype.ext (congrArg (gauge Λ) he)

private instance sample_add (Λ : Region) : MeasurableAdd (Sample Λ) :=
  ⟨fun _ => (continuous_const.add continuous_id).measurable,
    fun _ => (continuous_id.add continuous_const).measurable⟩

private instance ambient_left (Λ : Region) : (ambient Λ).IsAddLeftInvariant := by
  unfold ambient
  let _ : (volume : Measure V).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  apply Measure.prod.instIsAddLeftInvariant

theorem shift_integral {Λ : Region} (f : Sample Λ → ℝ)
    (hf : ∀ m p, f (gauge Λ m + p) = f p) (v : Sample Λ) :
    (∫ p, f (v+p) ∂reference Λ) = ∫ p, f p ∂reference Λ := by
  let _ : Countable (gauge Λ).range := Set.countable_range (gauge Λ)
  have h := sample_domain Λ
  have h' := h.vadd_of_comm v
  have hi (g : (gauge Λ).range) (p : Sample Λ) : f (g +ᵥ p) = f p := by
    obtain ⟨m,hm⟩ := AddMonoidHom.mem_range.mp g.property
    change f (g.val + p) = _
    rw [← hm,hf]
  rw [reference_restrict, h.setIntegral_eq h' hi]
  exact ((measurePreserving_add_left (ambient Λ) v).setIntegral_image_emb
    (measurableEmbedding_addLeft v) f (domain Λ)).symm

theorem shift_integrable {Λ : Region} (f : Sample Λ → ℝ)
    (hf : ∀ m p, f (gauge Λ m + p) = f p) (v : Sample Λ)
    (hi : Integrable f (reference Λ)) :
    Integrable (fun p => f (v+p)) (reference Λ) := by
  let _ : Countable (gauge Λ).range := Set.countable_range (gauge Λ)
  have h := sample_domain Λ
  have h' := h.vadd_of_comm v
  have he (g : (gauge Λ).range) (p : Sample Λ) : f (g +ᵥ p) = f p := by
    obtain ⟨m,hm⟩ := AddMonoidHom.mem_range.mp g.property
    change f (g.val + p) = _
    rw [← hm,hf]
  rw [reference_restrict] at hi ⊢
  have ht := (h.integrableOn_iff h' he).mp hi
  have hp := ((measurePreserving_add_left (ambient Λ) v).integrableOn_comp_preimage
    (measurableEmbedding_addLeft v) (s := (fun p => v+p) '' domain Λ) (f := f)).mpr ht
  rw [Set.preimage_image_eq _ (add_right_injective v)] at hp
  exact hp

variable {Λ : Region}

lemma gauge_vertex (m : SiteShift Λ) (p : Sample Λ) (x : T) :
    u (fill Λ 0 (gauge Λ m + p)) x = lat (zeroExtend m x) + u (fill Λ 0 p) x := by
  by_cases h : x ∈ Λ
  · ext <;> simp [u,fill,gauge,zeroExtend,h,lat,cart] <;> ring
  · simp [u,fill,zeroExtend,h]

lemma gauge_slip (m : SiteShift Λ) (p : Sample Λ) (e : Edge) :
    (fill Λ 0 (gauge Λ m + p)).2 e =
      zeroExtend m (head e) - zeroExtend m (tail e) + (fill Λ 0 p).2 e := by
  by_cases h : e ∈ edges Λ
  · simp [gauge,fill,h]
  · have hh := h
    rw [edge_mem_iff,not_or] at hh
    simp [fill,h,zeroExtend,hh]

lemma gauge_B (m : SiteShift Λ) (p : Sample Λ) (e : Edge) :
    B (fill Λ 0 (gauge Λ m + p)) e = B (fill Λ 0 p) e := by
  simp only [B,d,gauge_vertex,gauge_slip,lat_add,lat_sub]
  abel

lemma gauge_q (m : SiteShift Λ) (p : Sample Λ) (f : Face) :
    q (fill Λ 0 (gauge Λ m + p)) f = q (fill Λ 0 p) f := by
  obtain ⟨x,c⟩ := f
  cases c <;> simp only [q,curl,gauge_slip,Bool.false_eq_true,↓reduceIte] <;>
    simp [head,tail,add_right_comm x a b] <;> abel

lemma gauge_density (w : Core) (β : ℝ) (F : Strain) (t : ℝ) (m : SiteShift Λ) (p : Sample Λ) :
    density Λ w β F t 0 (gauge Λ m + p) = density Λ w β F t 0 p := by
  let W := fun (k : ENNReal) (u : ℝ) => if k = ⊤ then (0:ℝ) else Real.exp (-β * (u+k.toReal))
  let z := fill Λ 0 (gauge Λ m + p)
  let y := fill Λ 0 p
  change W (cores Λ w z) (elastic Λ F t z) = W (cores Λ w y) (elastic Λ F t y)
  congr 1
  · simp [cores,z,y,gauge_q]
  · simp [elastic,z,y,P,gauge_B]

lemma gauge_position {v : V} (hv : reciprocal v) (x y : T) (m : SiteShift Λ) (p : Sample Λ) :
    position v x y (fill Λ 0 (gauge Λ m + p)) = position v x y (fill Λ 0 p) := by
  obtain ⟨r,hr⟩ := routes_exist x y
  simp only [position_path hr hv,edgeTest,gauge_B]


private instance neg_measurable (Λ : Region) : MeasurableNeg (Sample Λ) :=
  ⟨continuous_neg.measurable⟩

lemma neg_ambient (Λ : Region) : MeasurePreserving Neg.neg (ambient Λ) (ambient Λ) := by
  have hs : MeasurePreserving Neg.neg (Measure.count : Measure (Slip Λ)) Measure.count :=
    ⟨measurable_neg,Measure.map_neg_eq_self _⟩
  let _ : (volume : Measure V).IsNegInvariant := by
    have h : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
      ⟨measurable_neg,Measure.map_neg_eq_self _⟩
    exact ⟨(h.prod h).map_eq⟩
  have hz : MeasurePreserving Neg.neg (volume : Measure (Disp Λ)) volume :=
    ⟨measurable_neg,Measure.map_neg_eq_self (volume : Measure (Disp Λ))⟩
  exact hs.prod hz

lemma neg_domain (Λ : Region) :
    IsAddFundamentalDomain (gauge Λ).range (Neg.neg '' domain Λ) (ambient Λ) := by
  apply IsAddFundamentalDomain.mk'
    (measurableEmbedding_neg.measurableSet_image' (MeasurableSet.univ.prod
      (cell_measurable Λ))).nullMeasurableSet
  intro p
  have he (m : (gauge Λ).range) :
      m +ᵥ p ∈ Neg.neg '' domain Λ ↔ (-m) +ᵥ (-p) ∈ domain Λ := by
    change (∃ q ∈ domain Λ, -q = m.val + p) ↔ -m.val + -p ∈ domain Λ
    simp [neg_eq_iff_eq_neg,add_comm]
  let k : SiteShift Λ := fun i => (-⌊((-p).2 i).1⌋,-⌊((-p).2 i).2⌋)
  refine ⟨-(gauge Λ).rangeRestrict k,(he _).mpr ?_,?_⟩
  · rw [neg_neg]
    exact (gauge_iff Λ (-p) k).mpr rfl
  · intro m hm
    have h := (he m).mp hm
    obtain ⟨r,hr⟩ := AddMonoidHom.mem_range.mp (-m).property
    have he' : r = k := (gauge_iff Λ (-p) r).mp (by rw [hr]; exact h)
    apply neg_injective
    rw [neg_neg]
    exact Subtype.ext (hr.symm.trans (congrArg (gauge Λ) he'))

theorem gauge_inversion (f : Sample Λ → ℝ)
    (hf : ∀ m p, f (gauge Λ m + p) = f p) :
    (∫ p, f (-p) ∂reference Λ) = ∫ p, f p ∂reference Λ := by
  let _ : Countable (gauge Λ).range := Set.countable_range (gauge Λ)
  have hi (g : (gauge Λ).range) (p : Sample Λ) : f (g +ᵥ p) = f p := by
    obtain ⟨m,hm⟩ := AddMonoidHom.mem_range.mp g.property
    change f (g.val+p) = _
    rw [← hm,hf]
  rw [reference_restrict, (sample_domain Λ).setIntegral_eq (neg_domain Λ) hi]
  exact ((neg_ambient Λ).setIntegral_image_emb measurableEmbedding_neg f (domain Λ)).symm

end Orientation

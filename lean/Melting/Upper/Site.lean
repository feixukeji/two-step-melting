import Melting.Upper.Reach
import Orientation.Infinite.Fourier
import Orientation.Rotation

/-! Site integration on the half-open displacement cell. The inserted
component vanishes if all its endpoints are interior. -/
noncomputable section
open Orientation Orientation.Infinite MeasureTheory Real
namespace Melting.Upper

def lifts (Λ : Region) : SiteShift Λ →+ Disp Λ where
  toFun m i := vec (m i)
  map_zero' := by ext <;> simp [vec]
  map_add' := by intro m n; funext i; simp [vec]

lemma site_domain (Λ : Region) : IsAddFundamentalDomain (lifts Λ).range (cell Λ) volume := by
  apply IsAddFundamentalDomain.mk' (cell_measurable Λ).nullMeasurableSet
  intro z
  let k : SiteShift Λ := fun i => (-⌊(z i).1⌋,-⌊(z i).2⌋)
  have h (m : SiteShift Λ) : lifts Λ m + z ∈ cell Λ ↔ m = k :=
    by simpa [domain,Orientation.gauge,lifts,vec,k] using gauge_iff Λ (0,z) m
  refine ⟨(lifts Λ).rangeRestrict k,(h k).mpr rfl,?_⟩
  rintro ⟨g,hg⟩ ht
  obtain ⟨m,rfl⟩ := AddMonoidHom.mem_range.mp hg
  exact Subtype.ext (congrArg (lifts Λ) ((h m).mp ht))

variable {Λ : Region}

def PeriodicSites (f : Disp Λ → ℂ) := ∀ m z, f (lifts Λ m + z) = f z

lemma site_shift {f : Disp Λ → ℂ} (hf : PeriodicSites f) (v : Disp Λ) :
    (∫ z in cell Λ, f (v+z)) = ∫ z in cell Λ, f z := by
  let _ : Countable (lifts Λ).range := Set.countable_range (lifts Λ)
  let _ : MeasurableAdd (Disp Λ) := ⟨fun _ => (continuous_const.add continuous_id).measurable,
    fun _ => (continuous_id.add continuous_const).measurable⟩
  let _ : (volume : Measure V).IsAddLeftInvariant := Measure.prod.instIsAddLeftInvariant
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  have h := site_domain Λ
  have h' := h.vadd_of_comm v
  have hi (g : (lifts Λ).range) (p : Disp Λ) : f (g +ᵥ p) = f p := by
    obtain ⟨m,hm⟩ := AddMonoidHom.mem_range.mp g.property
    change f (g.val+p) = _
    rw [← hm,hf]
  rw [h.setIntegral_eq h' hi]
  exact ((measurePreserving_add_left volume v).setIntegral_image_emb
    (measurableEmbedding_addLeft v) f (cell Λ)).symm

def positionFactor (v : V) (x : ↥Λ) (z : Disp Λ) := phase (dot v (cart (z x)))

lemma position_add (v : V) (x : ↥Λ) (z z' : Disp Λ) :
    positionFactor v x (z+z') = positionFactor v x z * positionFactor v x z' := by
  rw [positionFactor,positionFactor,positionFactor,← phase_add]
  congr 1; simp [cart,dot]; ring

lemma position_periodic {v : V} (hv : Wave v) (x : ↥Λ) :
    PeriodicSites (positionFactor v x) := by
  obtain ⟨n,hn⟩ := reciprocal_integer hv.1
  intro m z
  rw [position_add]
  change phase (dot v (lat (m x))) * _ = _
  rw [hn,mul_comm _ (2*π),phase_period,one_mul]

def link (z : Disp Λ) (e : Edge) :=
  zeroExtend z (head e) - zeroExtend z (tail e)

def SupportedOn (S : Finset Edge) (f : Disp Λ → ℂ) :=
  ∀ z z', (∀ e ∈ S, link z e = link z' e) → f z = f z'

def withSource (x : ↥Λ) (v : V) (f : Disp Λ → ℂ) :=
  ∫ z in cell Λ, positionFactor v x z * f z

theorem interior_zero {v : V} (hv : Wave v) (x : ↥Λ) {f : Disp Λ → ℂ}
    (hf : PeriodicSites f) {S : Finset Edge} (hl : SupportedOn S f)
    (hi : ∀ e ∈ S, tail e ∈ Λ ∧ head e ∈ Λ) : withSource x v f = 0 := by
  let t := latticeCoords ((π / Orientation.sq v) • v)
  let a : Disp Λ := fun _ => t
  have hp : positionFactor v x a = -1 := by
    have hn : Orientation.sq v ≠ 0 := fun h => hv.2 (sq_eq_zero.mp h)
    have he : dot v (cart t) = π := by
      unfold t
      rw [cart_latticeCoords]
      calc
        _ = (π / Orientation.sq v) * Orientation.sq v := by simp [dot,Orientation.sq]; ring
        _ = π := div_mul_cancel₀ _ hn
    change phase (dot v (cart t)) = _
    rw [he,phase,Complex.exp_pi_mul_I]
  have h (z : Disp Λ) : f (a+z) = f z := by
    apply hl
    intro e he
    simp [link,zeroExtend,(hi e he).1,(hi e he).2,a]
  have he := site_shift (f := fun z => positionFactor v x z * f z)
    (by intro m z; dsimp; rw [position_periodic hv x m z,hf m z]) a
  simp_rw [position_add,hp,neg_one_mul,h,neg_mul,integral_neg] at he
  exact neg_eq_self.mp he

theorem source_length {m : ℕ} {v : V} (hv : Wave v) (x : ↥(hex m))
    {f : Disp (hex m) → ℂ} (hf : PeriodicSites f) {S : Finset Edge}
    (hs : Hot.Rooted Hot.neighbors (starEdges 0) S) (hl : SupportedOn S f)
    (he : withSource x v f ≠ 0) : m ≤ S.card := by
  apply reach_hex hs
  by_contra hn
  apply he (interior_zero hv _ hf hl _)
  intro e h
  by_contra! ht
  exact hn ⟨e,h,by tauto⟩

end Melting.Upper

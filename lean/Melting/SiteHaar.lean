import Melting.ProductSeries
import Mathlib.MeasureTheory.Measure.Haar.Unique

noncomputable section
open MeasureTheory Orientation Real
namespace Melting.Hot
open scoped Classical

abbrev Sites (Λ : Region) := ↥Λ → Offset
abbrev Lifts (Λ : Region) := ↥Λ → Label
def castLabel (l : Label) : Offset := ((l.1.1,l.1.2),l.2)
def lifts (Λ : Region) : Lifts Λ →+ Sites Λ where
  toFun m i := castLabel (m i)
  map_zero' := by ext <;> simp [castLabel]
  map_add' := by intros; ext <;> simp [castLabel]

def cube := unitCell ×ˢ Set.Ico (0:ℝ) 1
def cubes (Λ : Region) := Set.univ.pi (fun _ : ↥Λ => cube)
def uniform (Λ : Region) : Measure (Sites Λ) := volume.restrict (cubes Λ)

lemma cubes_meas (Λ : Region) : MeasurableSet (cubes Λ) :=
  MeasurableSet.pi (Set.countable_univ) fun _ _ =>
    (measurableSet_Ico.prod measurableSet_Ico).prod measurableSet_Ico

instance siteBorel (Λ : Region) : BorelSpace (Sites Λ) := by
  letI : BorelSpace Offset := Prod.borelSpace (α := V) (β := ℝ)
  unfold Sites
  infer_instance

instance site_prob (Λ : Region) : IsProbabilityMeasure (uniform Λ) := by
  have hc : volume cube = 1 := by
    change ((volume.prod volume).prod volume) ((Set.Ico (0:ℝ) 1 ×ˢ Set.Ico (0:ℝ) 1) ×ˢ
      Set.Ico (0:ℝ) 1) = 1
    simp [Measure.prod_prod,Real.volume_Ico]
  constructor; simp [uniform,cubes,volume_pi_pi,hc]

variable {Λ : Region}

lemma lifts_iff (z : Sites Λ) (m : Lifts Λ) : lifts Λ m + z ∈ cubes Λ ↔
    m = fun i => ((-⌊(z i).1.1⌋,-⌊(z i).1.2⌋),-⌊(z i).2⌋) := by
  rw [show lifts Λ m = fun i => castLabel (m i) from rfl]
  simp only [cubes,cube,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_prod,unitCell,
    castLabel,Pi.add_apply,Prod.fst_add,Prod.snd_add,← Int.floor_eq_zero_iff,
    Int.floor_intCast_add,add_eq_zero_iff_eq_neg,funext_iff,Prod.ext_iff]

lemma site_domain (Λ : Region) :
    IsAddFundamentalDomain (lifts Λ).range (cubes Λ) volume := by
  apply IsAddFundamentalDomain.mk' (cubes_meas Λ).nullMeasurableSet
  intro z
  let k : Lifts Λ := fun i => ((-⌊(z i).1.1⌋,-⌊(z i).1.2⌋),-⌊(z i).2⌋)
  refine ⟨(lifts Λ).rangeRestrict k,(lifts_iff z k).mpr rfl,?_⟩
  rintro ⟨g,hg⟩ h
  obtain ⟨m,rfl⟩ := AddMonoidHom.mem_range.mp hg
  have he : m = k := (lifts_iff z m).mp h
  exact Subtype.ext (congrArg (lifts Λ) he)

lemma site_shift (f : Sites Λ → ℂ) (hf : ∀ m z, f (lifts Λ m+z) = f z) (v : Sites Λ) :
    (∫ z, f (v+z) ∂uniform Λ) = ∫ z, f z ∂uniform Λ := by
  let _ : Countable (lifts Λ).range := Set.countable_range (lifts Λ)
  letI : MeasurableAdd (Sites Λ) := ⟨fun _ => (continuous_const.add continuous_id).measurable,fun _ => (continuous_id.add continuous_const).measurable⟩
  letI : (volume : Measure V).IsAddLeftInvariant := Measure.prod.instIsAddLeftInvariant
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  letI : (volume : Measure Offset).IsAddLeftInvariant := Measure.prod.instIsAddLeftInvariant
    (μ := (volume : Measure V)) (ν := (volume : Measure ℝ))
  have h := site_domain Λ
  have h' := h.vadd_of_comm v
  have hi (g : (lifts Λ).range) (p : Sites Λ) : f (g +ᵥ p) = f p := by
    obtain ⟨m,hm⟩ := AddMonoidHom.mem_range.mp g.property
    change f (g.val+p) = _
    rw [← hm,hf]
  unfold uniform
  rw [h.setIntegral_eq h' hi]
  exact ((measurePreserving_add_left volume v).setIntegral_image_emb
    (measurableEmbedding_addLeft v) f (cubes Λ)).symm

lemma phase_integer (n : ℤ) : unitPhase n = 1 := by
  unfold unitPhase
  convert Complex.exp_int_mul_two_pi_mul_I n using 2
  push_cast; ring

lemma annihilate (L : Sites Λ →ₗ[ℝ] ℝ) (hL : ∀ m, ∃ n : ℤ, L (lifts Λ m) = n) :
    (∫ z, unitPhase (L z) ∂uniform Λ) = if ∀ z, L z = 0 then 1 else 0 := by
  split
  next h => simp [h]
  next h =>
    push Not at h
    obtain ⟨z,hz⟩ := h
    let v := ((1/2)/L z) • z
    have he : unitPhase (L v) = -1 := by
      rw [show L v = 1/2 by simp [v,div_mul_cancel₀ _ hz]]
      unfold unitPhase
      rw [show 2*π*(1/2) = π by ring,Complex.exp_pi_mul_I]
    have hp := site_shift (fun x => unitPhase (L x)) (by
      intro m y
      obtain ⟨n,hn⟩ := hL m
      rw [map_add,hn,phase_add,phase_integer,one_mul]) v
    simp only [map_add,phase_add,he,neg_one_mul,integral_neg] at hp
    exact neg_eq_self.mp hp

end Melting.Hot

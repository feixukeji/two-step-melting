import Melting.Monotone
import Melting.DrawLaw
import Melting.PathLower
import Orientation.Infinite.Kernel

noncomputable section
open Orientation MeasureTheory Real
namespace Melting

instance ref_nonzero (Λ : Region) : NeZero (ref Λ) := by
  constructor; intro h
  have hh : ref Λ ({0} ×ˢ Set.univ) = 1 := by simp [ref,Measure.prod_prod,volume_cell]
  simp [h] at hh

instance reference_nonzero (Λ : Region) : NeZero (reference Λ) := by
  constructor; intro h
  have hh := slice_mass Λ 0
  simp [h] at hh

instance borelDiscrete (Λ : Region) : BorelSpace (Discrete Λ) :=
  Prod.borelSpace (α := Slip Λ) (β := Turns Λ)
instance borelDraw (Λ : Region) : BorelSpace (Draw Λ) :=
  Prod.borelSpace (α := Discrete Λ) (β := Disp Λ)

variable {Λ : Region}
def forgetTurns (Λ : Region) : Draw Λ →+ Sample Λ where
  toFun t := (t.1.1,t.2)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma B_zero : sampleB (0 : Sample Λ) = 0 := by
  simpa only [sub_self] using sampleB_sub (0 : Sample Λ) 0

def coordinates (Λ : Region) : Draw Λ →+ Plane Λ where
  toFun z := (fun e => sampleB (forgetTurns Λ z) e,fun i => z.1.2 i)
  map_zero' := by ext <;> simp [B_zero]
  map_add' z t := by
    have h : sampleB (forgetTurns Λ (z+t)) =
        sampleB (forgetTurns Λ z) + sampleB (forgetTurns Λ t) := by
      rw [map_add,← sub_eq_iff_eq_add,← sampleB_sub,add_sub_cancel_right]
    exact Prod.ext (funext fun e => congrFun h e.val) (funext fun i => by simp)

lemma cont_sampleB (Λ : Region) (e) : Continuous fun z : Sample Λ => sampleB z e :=
  (Orientation.Infinite.cont_B e).comp
    ((Orientation.Infinite.cont_fill Λ).comp (continuous_const.prodMk continuous_id))

lemma cont_coordinates (Λ : Region) : Continuous (coordinates Λ) := by
  have hf : Continuous (forgetTurns Λ) := continuous_fst.fst.prodMk continuous_snd
  apply Continuous.prodMk
  · exact continuous_pi fun i => (cont_sampleB Λ i.val).comp hf
  · exact continuous_pi fun i => (continuous_of_discreteTopology
      (f := fun m : Turns Λ => (m i : ℝ))).comp continuous_fst.snd

def encoding (Λ : Region) : Encoding (drawGauge Λ).range Λ where
  val := coordinates Λ
  vanishes := by
    rintro _ ⟨m,rfl⟩
    have hh : sampleB (Orientation.gauge Λ m) = 0 := by
      rw [← add_zero (Orientation.gauge Λ m)]
      exact (funext (gauge_B m 0)).trans B_zero
    apply Prod.ext
    · exact funext fun e => congrFun hh e.val
    · funext i; change ((0:ℤ) : ℝ) = 0; simp
  meas := fun F => (F.continuous_of_finiteDimensional.comp (cont_coordinates Λ)).measurable

def encoding₀ (Λ : Region) : Encoding (Orientation.gauge Λ).range Λ where
  val := (coordinates Λ).comp (embedSample Λ)
  vanishes := by
    rintro _ ⟨m,rfl⟩
    exact (encoding Λ).vanishes _ ⟨m,rfl⟩
  meas := by
    intro F
    have he : Continuous (embedSample Λ) :=
      (continuous_fst.prodMk continuous_const).prodMk continuous_snd
    exact (F.continuous_of_finiteDimensional.comp ((cont_coordinates Λ).comp he)).measurable

lemma coordinates_B (z : Draw Λ) : fieldB Λ ((encoding Λ).val z) = B (draw Λ 0 z).1 := by
  change fieldB Λ (coordinates Λ z) = sampleB (forgetTurns Λ z)
  funext e
  by_cases he : e ∈ edges Λ
  · simp [fieldB,coordinates,he]
  · simp [fieldB,he,sampleB,inactive_B _ e he]

lemma coordinates_S (z : Draw Λ) :
    fieldS Λ ((encoding Λ).val z) = fun e => ((draw Λ 0 z).2 e : ℝ) := by
  funext e
  by_cases he : e ∈ free Λ <;> simp [fieldS,encoding,coordinates,draw,he]

abbrev rawQ (Λ : Region) (w E β : ℝ) (z : Draw Λ) :=
  β * (encoding Λ).cost (fullRows Λ w E) z
abbrev rawQ₀ (Λ : Region) (w E β : ℝ) (z : Sample Λ) :=
  β * (encoding₀ Λ).cost (fullRows Λ w E) z

lemma gauss_full {w E : ℝ} (hw : 0 < w) (hE : 0 < E) (β : ℝ) :
    gauss (rawQ Λ w E β) = ρ Λ w E β 0 := by
  funext z
  rw [gauss,rawQ,Encoding.cost,full_norm hw hE,coordinates_B,coordinates_S]
  simp [ρ,weight,energy]

lemma sample_embed (z : Sample Λ) : draw Λ 0 (embedSample Λ z) = (fill Λ 0 z,0) := by
  refine Prod.ext rfl ?_
  funext e; simp [draw,embedSample]

lemma gauss_zero {w E β : ℝ} (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) :
    gauss (rawQ₀ Λ w E β) = density Λ (quadratic w) β 0 0 0 := by
  funext z
  change gauss (rawQ Λ w E β) (embedSample Λ z) = _
  rw [gauss_full hw hE,ρ,weight,sample_embed,density_zero hw hb,elastic_norm _ hw hb]
  have hc (f) : curl (0 : Edge → ℝ) f = 0 := by simp [curl]
  have hq (f) : localQ (sampleB z) 0 f = -curl (sampleB z) f := by simp [localQ,hc]
  rw [energy,show (fun e => (((fill Λ 0 z,(0 : Edge → ℤ))).2 e : ℝ)) = 0 by funext e; simp]
  change exp (-β * action Λ w E (sampleB z) 0) = _
  simp [action,hq,hc,Orientation.sq,dot]; ring_nf

def angular (Λ : Region) (α : ℝ) (x y : T) := α • (rotationRow Λ x - rotationRow Λ y)
def angularTest (α : ℝ) (x y : T) (z : Config) := cos (α*(Ω z x - Ω z y))
lemma angular_eq (α : ℝ) (x y : T) (z : Draw Λ) :
    cos ((encoding Λ).row (angular Λ α x y) z) = angularTest α x y (draw Λ 0 z) := by
  change cos (α * (angle (fieldB Λ ((encoding Λ).val z)) (fieldS Λ ((encoding Λ).val z)) x -
    angle (fieldB Λ ((encoding Λ).val z)) (fieldS Λ ((encoding Λ).val z)) y)) = _
  rw [coordinates_B,coordinates_S]; rfl

lemma angular_zero (α : ℝ) (x y : T) (z : Sample Λ) :
    cos ((encoding₀ Λ).row (angular Λ α x y) z) =
      cos (α*(omega x (fill Λ 0 z) - omega y (fill Λ 0 z))) := by
  change cos ((encoding Λ).row _ (embedSample Λ z)) = _
  rw [angular_eq,sample_embed]
  simp [angularTest,Ω,angle,endpoint,omega]

lemma position_eq (x y : T) {v : V} (hv : reciprocal v) :
    ∃ F : Plane Λ →ₗ[ℝ] ℝ, ∀ z : Draw Λ,
      cos ((encoding Λ).row F z) = pos v x y (draw Λ 0 z) := by
  obtain ⟨l,hl⟩ := routes_exist x y
  refine ⟨posRow Λ l.support (fun e => (l e:ℝ) • v),fun z => ?_⟩
  rw [pos,position_path hl hv]
  change cos (∑ e ∈ l.support, dot ((l e:ℝ) • v) (fieldB Λ ((encoding Λ).val z) e)) = _
  rw [coordinates_B]; rfl

end Melting

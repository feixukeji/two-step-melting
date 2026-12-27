import Melting.Projected
import Melting.Extra
import Melting.LocalRow

noncomputable section
open Orientation Real Finset MeasureTheory
namespace Melting.Hot

variable {Λ : Region} {K β w E : ℝ}

def baseState (z : KSpace Λ) := stateD (forgetKernel z)
def baseField (z : KSpace Λ) := fieldD (forgetKernel z)
def baseCost (E : ℝ) (z : KSpace Λ) := physicalCost E (baseField z)
def baseWeight (β E : ℝ) (z : KSpace Λ) := exp (-β * baseCost E z)

lemma base_weight_eq (w E β : ℝ) (z : KSpace Λ) :
    pinnedWeight Λ w E β (transport Λ (forgetKernel z)) = baseWeight β E z := by
  have hc : costQ (transport Λ (forgetKernel z)) = 0 :=
    (kernel_iff _).mpr z.1.property
  have hq (f) (hf : f ∈ faces Λ) :
      localQ (B (baseState z).1) (fun e => ((baseState z).2 e : ℝ)) f = 0 := by
    rw [localQ_eq,show Q (baseState z) f = 0 from (mask_iff _).mp hc f hf,lat_zero]
  rw [pinnedWeight,mask,ite_eq_left hc,mul_one]
  change exp (-β * action Λ w E (B (baseState z).1) (fun e => ((baseState z).2 e : ℝ))) = _
  rw [action,sum_eq_zero (s := faces Λ) (fun f hf => by rw [hq f hf,sq_zero]),mul_zero,add_zero]
  unfold baseWeight baseCost physicalCost baseField
  rw [fieldD_B,fieldD_S]; rfl

lemma base_integral (hΛ : IsBox Λ) (hw : 0 < w) (hE : 0 < E) (β : ℝ) (f : Config → ℝ)
    (hf : ∀ m : SiteShift Λ, ∀ z, f (draw Λ 0 (drawGauge Λ m+z)) = f (draw Λ 0 z)) :
    (∫ z, baseWeight β E z * f (baseState z) ∂kref Λ) =
      jac Λ * ∫ z, pinnedWeight Λ w E β z * f (draw Λ 0 z) ∂ref Λ := by
  let g := fun z : Draw Λ => pinnedWeight Λ w E β z * f (draw Λ 0 z)
  have h₀ (z) (hz : costQ z ≠ 0) : g z = 0 := by simp [g,pinnedWeight,mask,hz]
  have hg (m : SiteShift Λ) (z) : g (drawGauge Λ m+z) = g z := by
    have hy : (encoding Λ).val (drawGauge Λ m + z) = (encoding Λ).val z := by
      rw [map_add,(encoding Λ).vanishes _ ⟨m,rfl⟩,zero_add]
    unfold g pinnedWeight
    rw [hf,← gauss_full hw hE,mask,costQ_gauge]
    simp only [gauss,rawQ,Encoding.cost,hy,mask]
  have hi := kernel_integral (Λ := Λ) (fun z => g (transport Λ z))
    (fun z hz => h₀ _ (mt (kernel_iff z).mp hz))
  rw [transport_integral hΛ _ hg h₀] at hi
  rw [show jac Λ * (∫ z, pinnedWeight Λ w E β z * f (draw Λ 0 z) ∂ref Λ) = _ from hi.symm]
  apply integral_congr_ae
  filter_upwards with z
  dsimp only [g]; rw [base_weight_eq w E β z]; rfl

namespace Template
variable (L : Template Λ K) {t : Wind Λ → Wind Λ}

lemma tree_factor (ht : ∀ w, treeIndex Λ (turnShift Λ (t w)) = w) (z : KSpace Λ × Extra Λ) :
    treeCost (L.proj (Y Λ (L.toEnsemble t z))) = treeTerm z.2.1.2 z.2.2 := by
  rw [L.fiber_projection,treeCost,treeTerm]
  apply sum_congr rfl
  intro i _
  have hh : (fieldD (forgetKernel z.1) (treeEdge i)).2 = 0 := by
    have h₀ := congrFun (tree_embed z.1.1.val) i
    change (embedInts Λ z.1.1.val (treeEdge i)).2 = 0 at h₀
    change ((injectModes Λ (embedInts Λ z.1.1.val) + link Λ (bindSites (z.1.2,0))) (treeEdge i)).2 = _
    have hz (u : T) : zeroExtend (0 : Times Λ) u = 0 := by simp [zeroExtend]
    simp [injectModes,link,castLabel,siteLink,h₀,extend_pair,hz]
  have he (s : Times Λ) : (pureGauge s (treeEdge i)).2 =
      zeroExtend s i - zeroExtend s (i.val+a) := by
    simp [pureGauge,link,treeEdge,siteLink,head,tail,extend_pair]
  have hc (s : Times Λ) (k : Wind Λ) (x : T) :
      zeroExtend (timeDiff s k) x = zeroExtend s x - ((zeroExtend k x : ℤ) : ℝ) := by
    unfold zeroExtend; split <;> simp [timeDiff]
  have h := congrFun (ht z.2.1.2) i
  rw [turn_tree] at h
  rw [Pi.add_apply,Prod.snd_add,hh,zero_add,he,hc,hc,← h,Int.cast_sub]
  ring

lemma factor (ht : ∀ w, treeIndex Λ (turnShift Λ (t w)) = w)
    (β E : ℝ) (z : KSpace Λ × Extra Λ) :
    gauss (fun p => L.penalty β E (Y Λ p)) (L.toEnsemble t z) =
      baseWeight β E z.1 * auxWeight β z.2 := by
  rw [gauss,penalty_eval,tree_factor L ht,realChargeCost,L.fiber_Q,L.fiber_projection,pure_cost,
    baseWeight,auxWeight,← exp_add]
  unfold auxNorm baseCost baseField
  congr 1; ring

lemma pen_integral (hΛ : IsBox Λ) (hw : 0 < w) (hE : 0 < E) (β : ℝ) (f : Config → ℝ)
    (hf : ∀ m : SiteShift Λ, ∀ z, f (draw Λ 0 (drawGauge Λ m+z)) = f (draw Λ 0 z))
    (g : Ensemble Λ → ℝ)
    (hg : ∀ t : Wind Λ → Wind Λ, ∀ z, g (L.toEnsemble t z) = f (baseState z.1)) :
    (∫ z, gauss (fun u => L.penalty β E (Y Λ u)) z * g z ∂vol Λ) =
    (jac Λ * ∫ z, pinnedWeight Λ w E β z * f (draw Λ 0 z) ∂ref Λ) *
      ∫ z, auxWeight β z ∂extraRef Λ := by
  choose t ht using turn_onto hΛ
  rw [← L.integral_split ht,← base_integral hΛ hw hE β f hf,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [factor L ht,hg,mul_right_comm]

lemma pen_mass (hΛ : IsBox Λ) (hw : 0 < w) (hE : 0 < E) (β : ℝ) :
    (∫ z, gauss (fun u => L.penalty β E (Y Λ u)) z ∂vol Λ) =
      (jac Λ * ∫ z, pinnedWeight Λ w E β z ∂ref Λ) *
        ∫ z, auxWeight β z ∂extraRef Λ := by
  simpa only [mul_one] using L.pen_integral hΛ hw hE β (fun _ => 1) (fun _ _ => rfl)
    (fun _ => 1) (fun _ _ => rfl)

end Template
end Melting.Hot

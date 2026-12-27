import Melting.FiberFields

noncomputable section
open Orientation Real Finset
namespace Melting.Hot

variable {Λ : Region} {K : ℝ}

def pureGauge (t : Times Λ) := link Λ (bindSites (0,t))

lemma pure_out (t : Times Λ) (e : Edge) :
    realExtend Λ (pureGauge t) e = siteLink (bindSites (0,t)) e := by
  by_cases he : e ∈ edges Λ
  · simp [pureGauge,link,realExtend,he]
  · obtain ⟨ht,hh⟩ := not_or.mp (mt (edge_mem_iff Λ e).mpr he)
    simp [realExtend,he,siteLink,zeroExtend,ht,hh]
    rfl

def correct (t : Times Λ) : T → ℝ := fun i => -zeroExtend t i

lemma pure_B (z : Bonds Λ) (t : Times Λ) :
    realBonds Λ (z + pureGauge t) = liftX (correct t) (realBonds Λ z) := by
  rw [map_add]
  funext e
  have hv (x) : zeroExtend (0 : Disp Λ) x = 0 := by simp [zeroExtend]
  rw [Pi.add_apply,liftX]
  congr 1
  change gamma (realExtend Λ (pureGauge t) e).1 = _
  rw [pure_out]
  simp only [siteLink,extend_pair,hv,sub_zero,zero_sub,correct,← neg_smul,gamma_smul,gamma_cast]

lemma pure_S (z : Bonds Λ) (t : Times Λ) :
    realTurns Λ (z + pureGauge t) = liftS (correct t) (realTurns Λ z) := by
  rw [map_add]
  funext e
  rw [Pi.add_apply,liftS]
  congr 1
  change (realExtend Λ (pureGauge t) e).2 = _
  rw [pure_out]
  simp [siteLink,extend_pair,correct]; ring

lemma pure_Q (z : Bonds Λ) (t : Times Λ) :
    realCharge Λ (z + pureGauge t) = realCharge Λ z := by
  funext f
  simp only [realCharge,physQ,LinearMap.coe_mk,AddHom.coe_mk,pure_B,pure_S,lift_Q]

lemma pure_cost (E : ℝ) (z : Bonds Λ) (t : Times Λ) :
    physicalCost E (z + pureGauge t) = physicalCost E z := by
  rw [physicalCost,pure_B,pure_S,lift_P,lift_c]; rfl

lemma pure_angle (z : Bonds Λ) (t : Times Λ) (x : T) :
    angleRow Λ x (z + pureGauge t) = angleRow Λ x z + √3 * correct t x := by
  simp only [angleRow,LinearMap.coe_mk,AddHom.coe_mk,pure_B,pure_S,lift_angle]

def timeDiff (t : Times Λ) (k : Wind Λ) : Times Λ := fun i => t i - (k i:ℝ)
lemma correct_time (t : Times Λ) (k : Wind Λ) (i : T) :
    correct (timeDiff t k) i = ((zeroExtend k i : ℤ) : ℝ) - zeroExtend t i := by
  unfold correct zeroExtend
  split <;> simp [timeDiff]

def evalField (e : Edge) : Field →+ Offset where
  toFun z := locField z e
  map_zero' := by ext <;> simp [locField,castLabel]
  map_add' z w := by ext <;> simp [locField,castLabel] <;> ring

lemma field_sum (y : Charges Λ) (L : Template Λ K) :
    injectModes Λ (L.layer y) = L.liftReal (castQ y) := by
  funext e
  change evalField e (L.liftInt y) = _
  rw [Template.liftInt,map_sum]
  change _ = ∑ f, ((castQ y f).1 • locField (L.U f) e + (castQ y f).2 • locField (L.V' f) e)
  apply sum_congr rfl
  intro f _
  rw [map_add,map_zsmul,map_zsmul]
  simp [castQ,castT,Int.cast_smul_eq_zsmul]; rfl

lemma embed_decompose (z : Draw Λ) (t : Times Λ) (k : Wind Λ) :
    Y Λ (embedInts Λ z.1 + turnShift Λ k, bindSites (z.2,t)) =
    fieldD z + pureGauge (timeDiff t k) := by
  let m : Lifts Λ := fun i => (0,k i)
  have he : bindSites (z.2,t) = (lifts Λ m + bindSites (z.2,0)) + bindSites (0,timeDiff t k) := by
    ext i <;> simp [bindSites,lifts,castLabel,m,timeDiff]
  change injectModes Λ (embedInts Λ z.1 + jump Λ m) + link Λ (bindSites (z.2,t)) =
    injectModes Λ (embedInts Λ z.1) + link Λ (bindSites (z.2,0)) + _
  rw [he,map_add,map_add,map_add]
  have h := link_jump m
  unfold pureGauge
  rw [eq_neg_of_add_eq_zero_left h]; abel

namespace Template
variable (L : Template Λ K)
  (t : Wind Λ → Wind Λ) (z : KSpace Λ × Extra Λ)

lemma decompose :
    Y Λ (L.toEnsemble t z) =
      fieldD (forgetKernel z.1) + pureGauge (timeDiff z.2.2 (t z.2.1.2)) + L.liftReal (castQ z.2.1.1) := by
  rw [← embed_decompose,← field_sum]
  change injectModes _ (_ + L.layer z.2.1.1) + link _ (bindSites (z.1.2,z.2.2)) =
    injectModes _ (embedInts _ z.1.1.val + turnShift _ (t z.2.1.2)) +
      link _ (bindSites (z.1.2,z.2.2)) + _
  rw [map_add,add_right_comm]

lemma fiber_Q :
    realCharge Λ (Y Λ (L.toEnsemble t z)) = castQ z.2.1.1 := by
  rw [L.decompose,map_add,pure_Q,zero_charge,zero_add,← field_sum,layer,
    lift_cast _ (L.active _),L.right_inv]

lemma fiber_projection :
    L.proj (Y Λ (L.toEnsemble t z)) =
      fieldD (forgetKernel z.1) + pureGauge (timeDiff z.2.2 (t z.2.1.2)) := by
  change Y _ _ - L.liftReal (realCharge Λ _) = _
  rw [L.fiber_Q,L.decompose,add_sub_cancel_right]

end Template
end Melting.Hot

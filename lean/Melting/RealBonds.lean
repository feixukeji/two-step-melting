import Melting.LiftNorm
import Melting.Raise

noncomputable section
open Orientation Finset Real
namespace Melting.Hot

variable {Λ : Region}

def realExtend (Λ : Region) : Bonds Λ →ₗ[ℝ] (Edge → Offset) where
  toFun z i := if h : i ∈ edges Λ then z ⟨i,h⟩ else 0
  map_add' := by intros; funext i; split <;> simp [*]
  map_smul' := by intros; funext i; split <;> simp [*]

def realBonds (Λ : Region) : Bonds Λ →ₗ[ℝ] (Edge → V) where
  toFun z e := gamma (realExtend Λ z e).1
  map_add' z w := by ext <;> simp [gamma] <;> ring
  map_smul' t z := by ext <;> simp [gamma] <;> ring

def realTurns (Λ : Region) : Bonds Λ →ₗ[ℝ] (Edge → ℝ) where
  toFun z e := (realExtend Λ z e).2
  map_add' z w := by ext; simp
  map_smul' t z := by ext; simp

lemma realBonds_out (z : Bonds Λ) (e) (he : e ∉ edges Λ) : realBonds Λ z e = 0 := by
  simp [realBonds,realExtend,he]
lemma realTurns_out (z : Bonds Λ) (e) (he : e ∉ edges Λ) : realTurns Λ z e = 0 := by
  simp [realTurns,realExtend,he]

def physQ (Λ : Region) : Bonds Λ →ₗ[ℝ] (Face → V) where
  toFun z := localQ (realBonds Λ z) (realTurns Λ z)
  map_add' z w := by
    funext f
    simp only [map_add,localQ,curl,Pi.add_apply]
    split <;> ext <;> simp <;> ring
  map_smul' r z := by
    funext f
    simp only [map_smul,localQ,curl,Pi.smul_apply,RingHom.id_apply]
    split <;> ext <;> simp <;> ring

def realCharge (Λ : Region) : Bonds Λ →ₗ[ℝ] RealCharges Λ where
  toFun z i := unGamma (physQ Λ z i)
  map_add' z w := by ext <;> simp [unGamma] <;> ring
  map_smul' t z := by ext <;> simp [unGamma] <;> ring

def extension (Λ : Region) (e : Edge) : Bonds Λ →ₗ[ℝ] ℝ where
  toFun z := P (realBonds Λ z) e
  map_add' z w := by simp [P,dot]; ring
  map_smul' t z := by simp [P,dot]; ring

def vort (Λ : Region) (f : Face) : Bonds Λ →ₗ[ℝ] ℝ where
  toFun z := curl (realTurns Λ z) f
  map_add' z w := by simp only [map_add,curl,Pi.add_apply]; split <;> ring
  map_smul' t z := by
    simp only [map_smul,curl,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]; split <;> ring

def angleRow (Λ : Region) (x : T) : Bonds Λ →ₗ[ℝ] ℝ where
  toFun z := angle (realBonds Λ z) (realTurns Λ z) x
  map_add' z w := by
    simp only [angle,map_add,← add_div,← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl
    intro e _; unfold endpoint; split <;> simp [dot] <;> ring
  map_smul' a z := by
    simp only [angle,map_smul,RingHom.id_apply,smul_eq_mul,← mul_div_assoc,Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl
    intro e _; unfold endpoint; split <;> simp [dot] <;> ring

def physicalCost (E : ℝ) (z : Bonds Λ) :=
  (∑ e ∈ edges Λ, P (realBonds Λ z) e^2)/2 +
    E * ∑ f ∈ faces Λ, curl (realTurns Λ z) f ^ 2

def realChargeCost (z : Bonds Λ) := ∑ i, Orientation.sq (realCharge Λ z i)

def treeEdge (i : ↥Λ) : ↥(edges Λ) :=
  ⟨(i.val,0),(edge_mem_iff _ _).mpr (.inl i.property)⟩

def treeCost (z : Bonds Λ) := ∑ i : ↥Λ, (z (treeEdge i)).2 ^ 2

def L2 {X : Type} [AddCommGroup X] [Module ℝ X] (L : X →ₗ[ℝ] ℝ) :=
  QuadraticMap.linMulLin L L

@[simp] lemma L2_apply {X : Type} [AddCommGroup X] [Module ℝ X] (L : X →ₗ[ℝ] ℝ) (x : X) :
    L2 L x = L x ^ 2 := by rw [pow_two]; rfl

def physicalForm (Λ : Region) (E : ℝ) : QuadraticForm ℝ (Bonds Λ) :=
  (1/2 : ℝ) • (∑ e ∈ edges Λ, L2 (extension Λ e)) +
    E • (∑ f ∈ faces Λ, L2 (vort Λ f))

def chargeForm (Λ : Region) : QuadraticForm ℝ (Bonds Λ) :=
  ∑ f : ↥(faces Λ),
    (L2 ((LinearMap.fst ℝ ℝ ℝ).comp ((LinearMap.proj f).comp (realCharge Λ))) +
     L2 ((LinearMap.snd ℝ ℝ ℝ).comp ((LinearMap.proj f).comp (realCharge Λ))))

def treeForm (Λ : Region) : QuadraticForm ℝ (Bonds Λ) :=
  ∑ i : ↥Λ, L2 (xyz (treeEdge i) 2)

lemma phys_eval (E : ℝ) (z : Bonds Λ) : physicalForm Λ E z = physicalCost E z := by
  simp [physicalForm,physicalCost,extension,vort]; ring
lemma charge_eval (z : Bonds Λ) : chargeForm Λ z = realChargeCost z := by
  simp [chargeForm,realChargeCost,Orientation.sq,dot,pow_two]
lemma tree_eval (z : Bonds Λ) : treeForm Λ z = treeCost z := by
  simp [treeForm,treeCost,xyz]

variable {K : ℝ}
namespace Template
variable (L : Template Λ K)

def proj : Bonds Λ →ₗ[ℝ] Bonds Λ :=
  LinearMap.id - L.liftReal.comp (realCharge Λ)

def penalty (β E : ℝ) : QuadraticForm ℝ (Bonds Λ) :=
  β • ((physicalForm Λ E).comp L.proj + (treeForm Λ).comp L.proj + chargeForm Λ)

lemma penalty_eval (β E : ℝ) (z : Bonds Λ) : L.penalty β E z =
    β * (physicalCost E (L.proj z) + treeCost (L.proj z) + realChargeCost z) := by
  simp [penalty,phys_eval,tree_eval,charge_eval]; ring

lemma penalty_nonneg {β E : ℝ} (hb : 0 < β) (hE : 0 < E) (z : Bonds Λ) :
    0 ≤ L.penalty β E z := by
  rw [L.penalty_eval]
  have hc : 0 ≤ realChargeCost z := sum_nonneg fun _ _ => sq_nonneg' _
  unfold physicalCost treeCost
  positivity

end Template
end Melting.Hot

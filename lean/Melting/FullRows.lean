import Melting.ElasticRows
import Melting.Coercive

noncomputable section
open Orientation Real
namespace Melting

abbrev Plane (Λ : Region) := BondArray Λ × (↥(free Λ) → ℝ)
abbrev FullIndex (Λ : Region) := ElasticIndex Λ ⊕ ↥(faces Λ)

variable {Λ : Region}
def fieldB (Λ : Region) : Plane Λ →ₗ[ℝ] (Edge → V) where
  toFun z e := if h : e ∈ edges Λ then z.1 ⟨e,h⟩ else 0
  map_add' z t := by funext e; split <;> simp [*]
  map_smul' a z := by funext e; split <;> simp [*]

def fieldS (Λ : Region) : Plane Λ →ₗ[ℝ] (Edge → ℝ) where
  toFun z e := if h : e ∈ free Λ then z.2 ⟨e,h⟩ else 0
  map_add' z t := by funext e; split <;> simp [*]
  map_smul' a z := by funext e; split <;> simp [*]

def fieldQ (Λ : Region) : Plane Λ →ₗ[ℝ] (Face → V) where
  toFun z := localQ (fieldB Λ z) (fieldS Λ z)
  map_add' z w := by
    funext f
    simp only [map_add,localQ,curl,Pi.add_apply]
    split <;> ext <;> simp <;> ring
  map_smul' r z := by
    funext f
    simp only [map_smul,localQ,curl,Pi.smul_apply,RingHom.id_apply]
    split <;> ext <;> simp <;> ring

def fieldC (Λ : Region) : Plane Λ →ₗ[ℝ] (Face → ℝ) where
  toFun z := curl (fieldS Λ z)
  map_add' z w := by
    funext f
    simp only [map_add,curl,Pi.add_apply]
    split <;> ring
  map_smul' r z := by
    funext f
    simp only [map_smul,curl,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    split <;> ring

def fullRows (Λ : Region) (w E : ℝ) : Plane Λ →ₗ[ℝ] EuclideanSpace ℝ (FullIndex Λ) where
  toFun z := WithLp.toLp 2 (Sum.elim (Sum.elim (fun e => √(1/2) * P (fieldB Λ z) e)
    (Sum.elim (fun f => √w * (fieldQ Λ z f).1) (fun f => √w * (fieldQ Λ z f).2)))
    (fun f => √E * fieldC Λ z f))
  map_add' z t := by
    ext i
    rcases i with (i|i|i)|i <;> simp [P,dot] <;> ring
  map_smul' a z := by
    ext i
    rcases i with (i|i|i)|i <;> simp [P,dot] <;> ring

lemma full_norm {w E : ℝ} (hw : 0 < w) (hE : 0 < E) (z : Plane Λ) :
    ‖fullRows Λ w E z‖^2 = action Λ w E (fieldB Λ z) (fieldS Λ z) := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_sum_type,action]
  simp only [fullRows,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,
    Sum.elim_inl,Sum.elim_inr,mul_pow,sq_sqrt hw.le,sq_sqrt hE.le,
    sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
  rw [← Finset.sum_add_distrib,← Finset.sum_attach (edges Λ),
    ← Finset.sum_attach (faces Λ),← Finset.sum_attach (faces Λ)]
  simp only [Finset.univ_eq_attach,← Finset.mul_sum,fieldQ,fieldC,
    LinearMap.coe_mk,AddHom.coe_mk,Orientation.sq,dot,pow_two,← mul_add]
  ring

theorem full_injective (hΛ : IsBox Λ) {w E : ℝ} (hw : 0 < w) (hE : 0 < E) :
    Function.Injective (fullRows Λ w E) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have hh := full_norm hw hE z
  rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hh
  obtain ⟨h₁,h₂⟩ := definite hΛ hw hE _ _ (fun e he => by simp [fieldB,he])
    (fun e he => by simp [fieldS,he]) hh.symm
  apply Prod.ext
  · funext i; simpa [fieldB,i.property] using congrFun h₁ i.val
  · funext i; simpa [fieldS,i.property] using congrFun h₂ i.val

def rotationRow (Λ : Region) (x : T) : Plane Λ →ₗ[ℝ] ℝ where
  toFun z := angle (fieldB Λ z) (fieldS Λ z) x
  map_add' z w := by
    simp only [angle,map_add,← add_div,← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl
    intro e _; unfold endpoint; split <;> simp [dot] <;> ring
  map_smul' a z := by
    simp only [angle,map_smul,RingHom.id_apply,smul_eq_mul,← mul_div_assoc,Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl
    intro e _; unfold endpoint; split <;> simp [dot] <;> ring

def posRow (Λ : Region) (D : Finset Edge) (v : Edge → V) : Plane Λ →ₗ[ℝ] ℝ where
  toFun z := ∑ e ∈ D, dot (v e) (fieldB Λ z e)
  map_add' z t := by
    simp only [map_add,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by simp [dot]; ring
  map_smul' a z := by
    simp only [map_smul,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by simp [dot]; ring

end Melting

import Melting.Fine.Scalar.Partition
import Melting.Fine.Scalar.Smooth
import Melting.Fine.ChargeMoment

/-! Seven real coordinates per padded cell: the three longitudinal
extensions, and the two Cartesian components of each curl. -/
noncomputable section
open Real Orientation Finset Melting.Upper.Block
open scoped RealInnerProductSpace
namespace Melting.Fine.Scalar

abbrev domain (n : ℕ) := box 0 n
abbrev pad (n : ℕ) := box (-1,-1) (n+1)
abbrev Channel := Fin 3 ⊕ (Bool × Axis)
abbrev Index (n : ℕ) := ↥(pad n) × Channel
abbrev Output (n : ℕ) := EuclideanSpace ℝ (Index n)
abbrev Bonds (n : ℕ) := BondArray (domain n)

variable {n : ℕ} {w β r : ℝ}

lemma edge_in (n : ℕ) : edges (domain n) ⊆ pad n ×ˢ (univ : Finset (Fin 3)) := by
  intro e he
  have h := edge_band e he
  simp [pad,band,box_mem] at h ⊢
  omega

lemma face_in (n : ℕ) : faces (domain n) ⊆ pad n ×ˢ (univ : Finset Bool) := by
  intro f hf
  have h := face_band f hf
  simp [pad,band,box_mem] at h ⊢
  omega

def out (w β : ℝ) (X : Edge → V) (x : T) : Channel → ℝ := Sum.elim
  (fun i => √β * P X (x,i))
  (fun j => √(2*β*w) * coord (curl X (x,j.1)) j.2)

def energyMap (n : ℕ) (w β : ℝ) : Bonds n →ₗ[ℝ] Output n where
  toFun X := WithLp.toLp 2 fun i => out w β (extendB _ X) i.1 i.2
  map_add' X Y := by
    have he (f) : curl (extendB _ (X+Y)) f = curl (extendB _ X) f + curl (extendB _ Y) f :=
      map_add (curlRow _ f) _ _
    ext ⟨x,i⟩
    cases i
    · simp [out,P,dot]; ring
    · simp only [PiLp.add_apply,out,Sum.elim_inr,he]
      simp [coord]; split <;> ring
  map_smul' a X := by
    have he (f) : curl (extendB _ (a • X)) f = a • curl (extendB _ X) f :=
      map_smul (curlRow _ f) _ _
    ext ⟨x,i⟩
    cases i
    · simp [out,P,dot]; ring
    · simp only [PiLp.smul_apply,out,Sum.elim_inr,he]
      simp [coord]; split <;> ring

lemma channel_norm (hw : 0 < w) (hb : 0 < β) (X : Edge → V) (x : T) :
    ∑ i, out w β X x i ^ 2 =
      β * (∑ j : Fin 3, P X (x,j)^2) +
      (2*β*w) * ∑ j : Bool, Orientation.sq (curl X (x,j)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [out,Sum.elim_inl,Sum.elim_inr,mul_pow,sq_sqrt hb.le,
    sq_sqrt (by positivity : 0 ≤ 2*β*w),Fin.sum_univ_two,coord,↓reduceIte,← mul_sum]
  simp [Orientation.sq,dot,pow_two]

lemma energy_norm (hw : 0 < w) (hb : 0 < β) (X : Bonds n) :
    ‖energyMap n w β X‖^2 = 2 * action (domain n) w β X := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  change (∑ x : ↥(pad n), ∑ i, out w β (extendB _ X) x i ^ 2) = _
  simp_rw [channel_norm hw hb]
  rw [univ_eq_attach,sum_attach (pad n) (fun x => β * (∑ i : Fin 3, P (extendB _ X) (x,i)^2) +
    (2*β*w) * ∑ j : Bool, Orientation.sq (curl (extendB _ X) (x,j)))]
  rw [action,original_eval,elastic_eval,curl_eval,
    sum_subset (edge_in n) (fun e _ he => by simp [P,inactive X e he,dot]),
    sum_subset (face_in n) (fun f _ hf => by rw [inactive_curl _ (inactive X) f hf,sq_zero]),
    sum_product,sum_product]
  simp only [sum_add_distrib,← mul_sum]
  ring

def frame (n : ℕ) (hw : 0 < w) (hb : 0 < β) (hc : Strain.rate w β ≤ π*r) :
    Frame (action (domain n) w β) (diag (domain n) r) (Output n) :=
  ⟨energyMap n w β,definite _ hw hb,diagonal_pos _ hw hb hc,dominates _ hw hb hc,
    energy_norm hw hb⟩

def faceBlock (u v : V) : Channel → ℝ := Sum.elim (fun _ => 0)
  (fun j => coord (if j.1 then u else v) j.2)

def source (n : ℕ) (w β : ℝ) (h : Face → V) : Output n :=
  WithLp.toLp 2 fun i =>
    √(2*β*w) * faceBlock (h (i.1,true)) (h (i.1,false)) i.2

lemma source_cell (hw : 0 < w) (hb : 0 < β) (h : Face → V) (X : Edge → V) (x : T) :
    (∑ i, out w β X x i * (√(2*β*w)*faceBlock (h (x,true)) (h (x,false)) i)) =
    (2*β*w) * ∑ j : Bool, dot (h (x,j)) (curl X (x,j)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [out,Sum.elim_inl,Sum.elim_inr,faceBlock,mul_zero,sum_const_zero,zero_add,
    Fintype.sum_bool,Fin.sum_univ_two,Bool.false_eq_true,↓reduceIte,
    mul_mul_mul_comm (√(2*β*w)) _ (√(2*β*w)),mul_self_sqrt (by positivity : 0 ≤ 2*β*w)]
  simp [dot,coord]; ring

lemma source_inner (hw : 0 < w) (hb : 0 < β) (h : Face → V) (X : Bonds n) :
    ⟪source n w β h,energyMap n w β X⟫ = 2*β*w *
      ∑ f ∈ faces (domain n), dot (h f) (curl (extendB _ X) f) := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  simp only [source,energyMap,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,
    RCLike.inner_apply,conj_trivial]
  simp_rw [source_cell hw hb]
  rw [← mul_sum,sum_subset (face_in n) (fun f _ hf => by
    simp [inactive_curl _ (inactive X) f hf,dot]),sum_product,← sum_attach (pad n)]
  rfl

lemma probe_inner (hw : 0 < w) (hb : 0 < β) (h : Face → V) (z : Sample (domain n)) :
    ⟪source n w β h,energyMap n w β (bondsAt _ z)⟫ =
      -Strain.probe h (domain n) w β z := by
  rw [source_inner hw hb,extendB_bonds]
  have he (x y : V) : dot x (-y) = -dot x y := by simp [dot]; ring
  simp only [sampleB,curl_B,he,sum_neg_distrib,mul_neg,Strain.probe,faceTest,state]

end Melting.Fine.Scalar

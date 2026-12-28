import Melting.Fine.Upper.Law
import Melting.Fine.Upper.Mixture

/-! Comparison on the augmented space. The unperturbed scalar is
independent of the angular insertion and drops out of the ratio. -/
noncomputable section
open Orientation Real MeasureTheory Finset
open Melting.Upper.Block
namespace Melting.Fine.Upper

def old (Λ : Region) (w β : ℝ) : QuadraticForm ℝ (Strain.Aug Λ) :=
  (original Λ (β*w) β).comp (LinearMap.fst ℝ _ _) +
  QuadraticMap.linMulLin (LinearMap.snd ℝ _ _) (LinearMap.snd ℝ _ _)
def diff (Λ : Region) (U : Edge → V) (e : ↥(edges Λ)) : Strain.Aug Λ →ₗ[ℝ] V where
  toFun x := Strain.coords (x.1 e) - x.2 • U e
  map_add' x y := by simp [add_smul]; abel
  map_smul' t x := by simp [smul_sub,mul_smul]
def new (Λ : Region) (r a : ℝ) (U : Edge → V) : QuadraticForm ℝ (Strain.Aug Λ) :=
  (π*r) • (∑ e, vSq.comp (diff Λ U e)) +
  a • QuadraticMap.linMulLin (LinearMap.snd ℝ _ _) (LinearMap.snd ℝ _ _)

variable {Λ : Region} {w β r a : ℝ} {U F : Edge → V}
lemma old_eval (w β : ℝ) (z : Strain.Aug Λ) :
    old Λ w β z = β/2 * elasticSq Λ z.1 + β*w*curlSq Λ z.1 + z.2^2 := by
  simp [old,original_eval,pow_two]
lemma new_eval (r a : ℝ) (U : Edge → V) (z : Strain.Aug Λ) :
    new Λ r a U z = raw r U z.2 z.1 + a*z.2^2 := by
  simp [new,raw,Strain.size,vSq_eval,diff,Orientation.sq,dot,pow_two]

lemma original_eq (hw : 0 < w) (hb : 0 < β) (z : Space Λ) :
    gauss (fun z => old Λ w β (emb Λ z)) z =
      Orientation.density Λ (quadratic w) β 0 0 0 z.1 * exp (-(1:ℝ)*z.2^2) := by
  rw [gauss,old_eval,density_zero hw hb,elastic_norm Λ hw hb,elastic_eval,curl_eval]
  change exp (-(β/2 * (∑ e ∈ edges Λ, P (extendB Λ (bondsAt Λ z.1)) e ^2) +
    β*w * (∑ f ∈ faces Λ, Orientation.sq (curl (extendB Λ (bondsAt Λ z.1)) f)) + z.2^2)) = _
  rw [extendB_bonds,neg_add,exp_add,neg_one_mul]

lemma raised_eq (r a : ℝ) (U : Edge → V) :
    gauss (fun z => new Λ r a U (emb Λ z)) = density r a U := by
  funext z
  rw [gauss,new_eval,neg_add,exp_add,mul_comm,density,mass,neg_mul]; rfl

lemma orig_int (hw : 0 < w) (hb : 0 < β) (Λ : Region) :
    Integrable (gauss (fun z => old Λ w β (emb Λ z))) (joint Λ) := by
  simp_rw [show gauss (fun z => old Λ w β (emb Λ z)) = _ from funext (original_eq hw hb)]
  exact (integrable_density Λ 0 0 0 (admissible_quadratic hw) hb).mul_prod
    (integrable_exp_neg_mul_sq one_pos)

lemma sourceChar (Λ : Region) (F : Edge → V) :
    ∃ f : Space Λ →+ ℝ, Character (pad Λ).range f ∧ ∀ z, f z = arg F z := by
  have hh (x y : Space Λ) : arg F (x+y) = arg F x + arg F y := by
    unfold arg test
    rw [← mul_add,← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun e _ => by simp [dot]; ring
  let f : Space Λ →+ ℝ := ⟨⟨arg F,by simp [arg,test,dot]⟩,hh⟩
  refine ⟨f,⟨arg_meas Λ _,?_⟩,fun _ => rfl⟩
  intro m hm
  have h₀ : bondsAt Λ m.1 = 0 := congrArg Prod.fst ((readable Λ).1 m hm)
  refine ⟨0,?_⟩
  change arg F m = _
  simp [arg,test,h₀,dot]

lemma old_nn (hw : 0 < w) (hb : 0 < β) (z : Strain.Aug Λ) : 0 ≤ old Λ w β z := by
  rw [old_eval,elastic_eval,curl_eval]
  have hn := sum_nonneg (s := faces Λ) (fun f _ => sq_nonneg' (curl (extendB Λ z.1) f))
  positivity

def Dominates (Λ : Region) (w β r a : ℝ) (U : Edge → V) :=
  ∀ z, old Λ w β z ≤ new Λ r a U z

lemma Dominates.int (h : Dominates Λ w β r a U) (hw : 0 < w) (hb : 0 < β) :
    Integrable (density r a U) (joint Λ) := by
  rw [← raised_eq]
  have hi := orig_int hw hb Λ
  simp only [show ∀ Q : QuadraticForm ℝ (Strain.Aug Λ),
    gauss (fun z => Q (emb Λ z)) = Strain.wt (emb Λ) Q 0 from fun Q => by
      funext z; simp [gauss,Strain.wt]] at hi ⊢
  exact Strain.wt_mono (emb_meas Λ) h hi

lemma Dominates.slice (h : Dominates Λ w β r a U) (hw : 0 < w) (hb : 0 < β) :
    Integrable (mass r U 0) (reference Λ) := by
  have hh (Q : QuadraticForm ℝ (Strain.Aug Λ)) (z : Sample Λ) :
      Strain.wt (Strain.inject Λ) Q 0 z = gauss (fun z => Q (emb Λ z)) (z,0) := by
    rw [Strain.wt,add_zero]; rfl
  have hi : Integrable (Strain.wt (Strain.inject Λ) (old Λ w β) 0) (reference Λ) := by
    convert integrable_density Λ 0 0 0 (admissible_quadratic hw) hb using 1
    funext z; rw [hh,original_eq hw hb]; simp
  convert Strain.wt_mono (Strain.inject_meas Λ) h hi using 1
  funext z
  rw [hh,raised_eq]; simp [density]

end Melting.Fine.Upper

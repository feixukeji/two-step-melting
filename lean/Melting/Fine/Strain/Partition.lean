import Melting.Fine.Strain.Forms
import Melting.Fine.Strain.Minimum

/-! Evaluating the two augmented forms on the sample measure. -/
noncomputable section
open Orientation MeasureTheory Finset Real
open Melting.Upper.Block
namespace Melting.Fine.Strain
variable {Λ : Region} {w β r : ℝ}

lemma source_density (hw : 0 < w) (β : ℝ) (Λ : Region) (F : Orientation.Strain) (s : ℝ) :
    wt (inject Λ) (source Λ F w β) (load Λ F s) =
      density Λ (quadratic w) β F s 0 := by
  funext z
  rw [wt,source_eval,density_eq hw]
  have hp (e : Edge) (he : e ∈ edges Λ) :
      P (extendB Λ (bondsAt Λ z + s • U Λ F)) e =
        P (sampleB z) e + s*strain F e := by
    rw [map_add,map_smul,extendB_bonds,P,Pi.add_apply,Pi.smul_apply,extend_U he,diff]
    simp [P,strain,applyF,dot]; ring
  simp only [inject,AddMonoidHom.coe_mk,ZeroHom.coe_mk,load,Prod.fst_add,Prod.snd_add,
    zero_add,add_sub_cancel_right,elastic_eval,curl_eval,extendB_bonds]
  rw [sum_congr rfl fun e he => congrArg (fun t : ℝ => t^2) (hp e he)]

lemma source_int (hw : 0 < w) (hb : 0 < β) (Λ : Region) (F : Orientation.Strain) (s : ℝ) :
    Integrable (wt (inject Λ) (source Λ F w β) (load Λ F s)) (reference Λ) := by
  rw [source_density hw]
  exact integrable_density Λ F s 0 (admissible_quadratic hw) hb

lemma target_int (hw : 0 < w) (hb : 0 < β) (Λ : Region) (F : Orientation.Strain) (s : ℝ) :
    Integrable (wt (inject Λ) (target Λ F w β) (load Λ F s)) (reference Λ) :=
  wt_mono (inject_meas Λ) (comparison hw hb F) (source_int hw hb _ _ _)

lemma coords_cart (x : V) : coords (cart x) = x := by
  have h : √3 ≠ 0 := by positivity
  ext <;> simp [coords,latticeCoords,cart] <;> field_simp
  ring

lemma sample_coords (m : Slip Λ) (z : Disp Λ) (e : ↥(edges Λ)) :
    coords (bondsAt Λ (m,z) e) = Upper.link z e - cast (m e) := by
  have he (x : T) : u (fill Λ 0 (m,z)) x = cart (zeroExtend z x) := rfl
  rw [bondsAt_apply,sampleB,B,d,he,he,map_sub,map_sub,coords_cart,coords_cart,lat,coords_cart]
  simp [Upper.link,cast,fill,e.property]

lemma target_weight (F : Orientation.Strain) (w β s : ℝ) (z : Disp Λ) (m : Slip Λ) :
    wt (inject Λ) (target Λ F w β) (load Λ F s) (m,z) =
      exp (-fee Λ F w β*s^2) * ∏ e : ↥(edges Λ),
        atom (rate w β) (Upper.link z e + (s • d (potential F)) e) (m e) := by
  rw [wt,target_eval]
  have he (e : ↥(edges Λ)) : coords ((inject Λ (m,z) + load Λ F s).1 e) =
      Upper.link z e + (s • d (potential F)) e - cast (m e) := by
    change coords (bondsAt Λ (m,z) e + s • d (affine F) e) = _
    rw [map_add,map_smul,sample_coords,Pi.smul_apply,coord_diff]
    abel
  have hs : (inject Λ (m,z) + load Λ F s).2 = s := zero_add _
  simp only [he,hs]
  rw [neg_add,add_comm,exp_add,← neg_mul,← neg_mul,mul_sum,exp_sum]
  rfl

lemma slip_average (hr : 0 < r) (U : Edge → V) (z : Disp Λ) :
    (∫ m : Slip Λ, ∏ e : ↥(edges Λ), atom r (Upper.link z e + U e) (m e) ∂Measure.count) =
      level r ^ (edges Λ).card * ∑ A ∈ (edges Λ).powerset, term r U A z := by
  rw [count_pi (↥(edges Λ)),integral_fintype_prod_eq_prod
    (fun e : ↥(edges Λ) => atom r (Upper.link z e + U e))]
  have hh (x) : (∫ m, atom r x m ∂Measure.count) = level r * (1 + small r x) := by
    rw [count_eq (integrable_count_iff.mpr (atom_sum hr x).norm),small,
      add_sub_cancel, mul_div_cancel₀ _ (level_pos hr).ne']
    rfl
  simp_rw [hh]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_coe]
  rw [← prod_subtype (edges Λ) (fun _ => Iff.rfl)
    (fun e => 1 + small r (Upper.link z e + U e)),prod_one_add]
  rfl

def independentZ (Λ : Region) (F : Orientation.Strain) (w β s : ℝ) :=
  part (reference Λ) (inject Λ) (target Λ F w β) (load Λ F s)

theorem independent_eval (hw : 0 < w) (hb : 0 < β) (hu : rate w β ≤ eps/4)
    (Λ : Region) (F : Orientation.Strain) (s : ℝ) :
    independentZ Λ F w β s = exp (-fee Λ F w β*s^2) *
      (level (rate w β) ^ (edges Λ).card * total Λ (rate w β) (s • d (potential F))) := by
  have hr := rate_pos hw hb
  have hi := target_int hw hb Λ F s
  rw [independentZ,part,reference,integral_prod_symm _ hi]
  simp_rw [target_weight,integral_const_mul,slip_average hr,integral_const_mul]
  rw [integral_finsetSum _ (fun _ _ => term_int hr hu _ _)]
  rfl

lemma compare_ratio (hw : 0 < w) (hb : 0 < β) (Λ : Region) (F : Orientation.Strain) (s : ℝ) :
    independentZ Λ F w β s / independentZ Λ F w β 0 ≤
      mass Λ (quadratic w) β F s 0 / mass Λ (quadratic w) β F 0 0 := by
  have hi := source_int hw hb Λ F 0
  rw [load_zero] at hi
  have hh := compare (reference_law Λ) (inject_meas Λ) (inject_zero Λ) _ _
    (comparison hw hb F) hi (source_int hw hb Λ F s)
  rw [← load_zero Λ F] at hh
  simp only [part,source_density hw] at hh
  exact hh

end Melting.Fine.Strain

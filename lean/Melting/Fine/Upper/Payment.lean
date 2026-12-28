import Melting.Fine.Upper.Sum
import Melting.Fine.Upper.Balance
import Melting.SmallFlow

/-! A slowly varying rotation differs on each occupied component from
an exact site gradient by at most its variation on that component. -/
noncomputable section
open Orientation Finset Real
open Melting.Upper (link endpoints)
open scoped Classical
namespace Melting.Fine.Upper

def row (U : Edge → V) (e : Edge) (v : T) := 2*π*pair v (U e)
def variation (g : Edge → ℝ) (A : SetE) := ∑ e ∈ A, g e

structure Local (Λ : Region) (d : ℝ) (U : Edge → V) (g : Edge → ℝ) : Prop where
  nn : ∀ e, 0 ≤ g e
  sup : ∀ e ∈ edges Λ, d * g e ≤ 1
  field : ∃ (H : T → ℝ) (R : T → V), (∀ x ∉ Λ, H x = 0) ∧
    ∀ e ∈ edges Λ, 4*π * (‖U e - H (tail e) • Orientation.d R e‖ +
        |H (head e)-H (tail e)|) ≤ g e ∧ ‖Orientation.d R e‖ ≤ 2

variable {Λ : Region} {d c p : ℝ} {U : Edge → V} {g : Edge → ℝ}

lemma pair_bound (v : T) (x : V) : |pair v x| ≤ length v * ‖x‖ := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,← Int.norm_eq_abs,← Int.norm_eq_abs,length,add_mul]
  exact add_le_add (mul_le_mul (Hot.int_abs_square _)
    (by rw [← Real.norm_eq_abs]; exact norm_fst_le _) (abs_nonneg _) (sq_nonneg _))
    (mul_le_mul (Hot.int_abs_square _)
      (by rw [← Real.norm_eq_abs]; exact norm_snd_le _) (abs_nonneg _) (sq_nonneg _))

lemma Local.piece (h : Local Λ d U g) {A : SetE} (hA : A ∈ parts (edges Λ)) {j}
    (hj : Allowed Λ j) (hp : Piece (occupied (edges Λ) j) A) :
    |phaseSum A (row U) j| ≤ variation g A * ∑ e ∈ A, length (j e) := by
  obtain ⟨H,R,h₀,hR⟩ := h.field
  let D := A.biUnion endpoints
  obtain ⟨hs,hc⟩ := part_mem.mp hA
  obtain ⟨x,hx,ht⟩ : ∃ x ∈ D, ∀ y ∈ D, y ∉ Λ → H x = 0 := by
    by_cases he : D ⊆ Λ
    · obtain ⟨e,he'⟩ := hc.1
      exact ⟨tail e,mem_biUnion.mpr ⟨e,he',by simp [endpoints]⟩,
        fun _ h hn => (hn (he h)).elim⟩
    obtain ⟨x,hx,hx'⟩ := not_subset.mp he
    exact ⟨x,hx,fun _ _ _ => h₀ _ hx'⟩
  let z : Disp Λ := fun i => H x • R i
  have hz (i) (hi : i ∈ D) : zeroExtend z i = H x • R i := by
    unfold zeroExtend; split
    · rfl
    next hn => simp [ht i hi hn]
  have hq := hj.2.piece hp z
  have eq : phaseSum A (row U) j =
      ∑ e ∈ A, 2*π * pair (j e) (U e-link z e) := by
    simp only [pair_sub,mul_sub,sum_sub_distrib,← mul_sum,hq,mul_zero,sub_zero,
      phaseSum,row]
  rw [eq,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro e he
  obtain ⟨hg,hr⟩ := hR e (hs he)
  have h₁ : tail e ∈ D := mem_biUnion.mpr ⟨e,he,by simp [endpoints]⟩
  have h₂ : head e ∈ D := mem_biUnion.mpr ⟨e,he,by simp [endpoints]⟩
  have hh := hc.oscillation H (tail e) x h₁ hx
  have hu : 2*π*‖U e-link z e‖ ≤ variation g A := by
    have heq : link z e = H x • Orientation.d R e := by
      rw [link,hz _ h₂,hz _ h₁,← smul_sub]; rfl
    rw [heq]
    have hi := norm_sub_le_norm_sub_add_norm_sub (U e) (H (tail e) • Orientation.d R e)
      (H x • Orientation.d R e)
    rw [← sub_smul,norm_smul,Real.norm_eq_abs] at hi
    have ht := sum_le_sum (s := A) (fun k hk => (hR k (hs hk)).1)
    rw [← mul_sum,sum_add_distrib] at ht
    have hb := single_le_sum (s := A) (f := fun k => ‖U k-H (tail k) • Orientation.d R k‖)
      (fun _ _ => norm_nonneg _) he
    unfold variation
    have hn := mul_le_mul_of_nonneg_left hr (abs_nonneg (H (tail e)-H x))
    apply le_trans _ ht
    rw [show 4*π = 2*π*2 by ring,mul_assoc (2*π)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hi,hb,hh,hn,norm_nonneg (U e-H (tail e) • Orientation.d R e)]
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  apply (mul_le_mul_of_nonneg_left (pair_bound _ _) (by positivity : 0 ≤ 2*π)).trans
  rw [mul_comm (length _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (length_nn _)

def activity (p : ℝ) := exp (9-p)*Hot.totalTaxi
lemma activity_pos (p) : 0 < activity p := mul_pos (exp_pos _) Hot.taxi_pos

lemma price_sum (hp : 9 ≤ p) (D : Finset T) (hd : 0 ∉ D) :
    ∑ v ∈ D, price (p-8) v ≤ activity p := by
  let i : T → Hot.Label := fun v => (v,0)
  have hi : Function.Injective i := fun _ _ h => congrArg Prod.fst h
  have hpos : 0 < π/(p-8) := div_pos pi_pos (by linarith)
  have hu : π/(p-8) ≤ π := div_le_self pi_pos.le (by linarith)
  have hz : 0 ∉ D.image i := by
    intro h; obtain ⟨v,hv,hv'⟩ := mem_image.mp h
    exact hd ((show v = 0 from hi hv') ▸ hv)
  have ht := Hot.sum_unmarked hpos hu _ hz
  rw [sum_image hi.injOn,show 1-π/(π/(p-8)) = 9-p by field_simp; ring] at ht
  exact le_trans (le_of_eq (sum_congr rfl fun v _ => by
    simp only [price,length,Hot.threeCoeff,Hot.coeff,i,Prod.fst_zero,Prod.snd_zero,sub_zero,
      Int.cast_zero,← exp_add]
    congr 1; field_simp; ring)) ht

lemma Local.alt (h : Local Λ d U g) (A : SetE) (ha : A ∈ parts (edges Λ)) :
    variation g A ≤ 1 ∨ d ≤ A.card := by
  by_cases hd : d ≤ A.card
  · exact .inr hd
  have ht := sum_le_sum (s := A) (fun e he => h.sup e ((part_mem.mp ha).1 he))
  rw [← mul_sum,sum_const,nsmul_eq_mul,mul_one] at ht
  have hp := lt_of_le_of_lt (Nat.cast_nonneg _) (lt_of_not_ge hd)
  left; unfold variation
  exact le_of_mul_le_mul_left (by linarith) hp

lemma Local.cost (_h : Local Λ d U g) (hc : 0 ≤ c) (hu : c ≤ 1/131072) :
    cost (variation g) c (parts (edges Λ)) ≤ 12*131072*c * ∑ e ∈ edges Λ, g e ^2 := by
  apply cost_sum (fun _ => sq_nonneg _) hc hu
  intro A hA
  have hn : (1:ℝ) ≤ A.card := by exact_mod_cast card_pos.mpr (part_mem.mp hA).2.1
  have hh : (∑ e ∈ A, g e)^2 ≤ A.card * ∑ e ∈ A, g e^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) g
  exact hh.trans (mul_le_mul_of_nonneg_right
    (by nlinarith) (sum_nonneg fun _ _ => sq_nonneg _))

end Melting.Fine.Upper

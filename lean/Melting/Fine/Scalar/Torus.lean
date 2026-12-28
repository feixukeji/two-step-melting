import Melting.Fine.Scalar.Theta
import Melting.Upper.Disjoint
import Melting.Upper.HolomorphicIntegral

/-! The coefficients before the logarithm are Haar integrals. They
factor for disjoint vertex supports and are invariant under gradients. -/
noncomputable section
open Orientation Finset Real MeasureTheory Metric
open Melting.Upper (link endpoints site_shift lifts site_split supported_reads integral_holo)
open Melting.Fine.Upper (SetE)
namespace Melting.Fine.Scalar.Gas

variable {Λ : Region} {S A : SetE} {r L : ℝ}

def term (r : ℝ) (X Y : Edge → V) (A : SetE) (z : Disp Λ) :=
  ∏ e ∈ A, kernel r (link z e + X e) (Y e)
def W (Λ : Region) (r : ℝ) (X Y : Edge → V) (A : SetE) :=
  ∫ z in cell Λ, term r X Y A z

lemma term_meas (Λ : Region) (r : ℝ) (X Y : Edge → V) (A : SetE) :
    Measurable (term (Λ := Λ) r X Y A) := by
  apply Finset.measurable_fun_prod
  intro i _
  have hm : Measurable (fun z : Disp Λ => link z i) := by unfold link zeroExtend; split_ifs <;> fun_prop
  exact (kernel_meas r _).comp (hm.add_const _)

lemma term_bound (h : Thin r L) (X Y : Edge → V) (hy : ∀ e ∈ A, ‖Y e‖ ≤ 1) (z : Disp Λ) :
    ‖term r X Y A z‖ ≤ Strain.price r ^ A.card := by
  rw [term,norm_prod,← prod_const]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => h.bound _ _ (hy i hi)

lemma term_int (h : Thin r L) (X Y : Edge → V) (hy : ∀ e ∈ A, ‖Y e‖ ≤ 1) :
    IntegrableOn (term r X Y A) (cell Λ) :=
  Integrable.of_bound (term_meas _ _ _ _ _).aestronglyMeasurable _
    (.of_forall (term_bound h X Y hy))

lemma integral_const_cell (Λ : Region) (a : ℝ) :
    (∫ _z in cell Λ, a) = a := by
  simp [integral_const,Measure.real,volume_cell]

lemma W_empty (Λ : Region) (r : ℝ) (X Y : Edge → V) : W Λ r X Y ∅ = 1 := by
  simp [W,term,integral_const,Measure.real,volume_cell]

lemma W_split (Λ : Region) (r : ℝ) (X Y : Edge → V) (A B : SetE) (h : Far A B) :
    W Λ r X Y (A ∪ B) = W Λ r X Y A * W Λ r X Y B := by
  have hd : Disjoint (A.biUnion endpoints) (B.biUnion endpoints) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,hix⟩ := mem_biUnion.mp hx
    obtain ⟨j,hj,hjx⟩ := mem_biUnion.mp hy
    apply h i hi j hj
    rw [Melting.Upper.endpoints_star] at hjx
    rcases mem_insert.mp hix with rfl|ht
    · exact mem_union_left _ hjx
    · rw [mem_singleton] at ht
      exact mem_union_right _ (ht ▸ hjx)
  have hh (D : SetE) : Melting.Upper.SupportedOn D (term (Λ := Λ) r X Y D) := by
    intro z z' hz
    exact prod_congr rfl fun i hi => by rw [hz i hi]
  have hs := site_split hd (supported_reads (hh A)) (supported_reads (hh B))
  simpa only [W,term,prod_union h.disjoint] using hs

lemma W_sparse (h : Thin r L) (Λ : Region) (X Y : Edge → V) (hy : ∀ e ∈ S, ‖Y e‖ ≤ 1) :
    Sparse (W Λ r X Y) S L := by
  refine ⟨W_empty _ _ _ _,fun A _ B _ => W_split _ _ _ _ A B,?_⟩
  intro A ha
  have hm : ‖W Λ r X Y A‖ ≤ Strain.price r ^ A.card :=
    (norm_integral_le_of_norm_le (integrable_const _) (.of_forall
      (term_bound h X Y (fun i hi => hy _ (ha hi))))).trans_eq (integral_const_cell _ _)
  have hl := one_pos.trans h.big
  exact (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ L^A.card)).trans
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg (Strain.price_pos _).le hl.le) h.tail _)

lemma Thin.real_series (h : Thin r L) (Λ : Region) (X : Edge → V) (A : SetE) :
    series (W Λ r X 0) A =
      ((∫ z in cell Λ, ∏ e ∈ A, Strain.kernel (π*r) (link z e + X e) /
        ((1/r^(1/2:ℝ))^2) : ℝ) : ℂ) := by
  rw [series,← integral_complex_ofReal]
  simp_rw [Complex.ofReal_prod,← h.real_kernel,prod_one_add]
  exact (integral_finsetSum A.powerset (fun D _ =>
    term_int (Λ := Λ) (A := D) h X 0 fun _ _ => by simp)).symm

lemma Thin.real_good (h : Thin r L) (Λ : Region) (X : Edge → V) (A : SetE) :
    (series (W Λ r X 0) A).im = 0 ∧ 0 < (series (W Λ r X 0) A).re := by
  have hn := ((W_sparse h Λ X (Y := 0) (S := A) (fun _ _ => by simp)).main h.big).ne
  have hr := h.pos
  rw [h.real_series,Complex.ofReal_ne_zero] at hn
  rw [h.real_series,Complex.ofReal_im,Complex.ofReal_re]
  exact ⟨rfl,lt_of_le_of_ne (integral_nonneg fun _ =>
    prod_nonneg fun _ _ => div_nonneg (Strain.kernel_pos (by positivity) _).le
      (sq_nonneg _)) hn.symm⟩

lemma Thin.real_lg (h : Thin r L) (Λ : Region) (X : Edge → V) (A : SetE) :
    lg (W Λ r X 0) A = (log (series (W Λ r X 0) A).re : ℂ) :=
  ((W_sparse h Λ X _ (fun _ _ => by simp)).main h.big).real (fun i _ => h.real_good _ _ i)

lemma W_shift (h : Thin r L) (X : Edge → V) (A : SetE) (u : Disp Λ) :
    (∫ z in cell Λ, term r X 0 A (u+z)) = W Λ r X 0 A := by
  apply site_shift (f := term r X 0 A) _ u
  intro m z
  apply prod_congr rfl
  intro e _
  have hi (x) : zeroExtend (lifts Λ m) x = Strain.cast (zeroExtend m x) := by
    unfold zeroExtend; split
    · rfl
    · simp [Strain.cast]; rfl
  have he : link (lifts Λ m) e = Strain.cast (zeroExtend m (head e)-zeroExtend m (tail e)) := by
    simp [link,hi,Strain.cast]
  rw [Strain.link_add,he,add_assoc,add_comm (Strain.cast _),Pi.zero_apply,h.periodic]

lemma W_congr (h : Thin r L) (X Y : Edge → V) (u : Disp Λ)
    (he : ∀ e ∈ A, link u e + X e = Y e) : W Λ r X 0 A = W Λ r Y 0 A := by
  rw [← W_shift h X A u]
  apply integral_congr_ae
  filter_upwards with z
  exact prod_congr rfl fun e hm => by rw [Strain.link_add,add_comm (link u e),add_assoc,he _ hm]

lemma coeff_congr (h : Thin r L) (X Y : Edge → V) (u : Disp Λ)
    (he : ∀ e ∈ A, link u e + X e = Y e) :
    coefficient (W Λ r X 0) A = coefficient (W Λ r Y 0) A := by
  apply delta_congr
  intro D hd
  rw [h.real_lg,h.real_lg]
  have hh : series (W Λ r X 0) D = series (W Λ r Y 0) D := sum_congr rfl fun E hE =>
    W_congr h X Y u (fun e hh => he _ (hd (mem_powerset.mp hE hh)))
  rw [hh]

def along (X Z : Edge → V) (s : ℝ) := fun i => X i+s • Z i

lemma coeff_holomorphic (h : Thin r L) (Λ : Region) (X Y Z : Edge → V)
    {U : Set ℂ} (ho : IsOpen U)
    (hb : ∀ z ∈ U, ∀ e ∈ A, ‖along Y Z z.im e‖ ≤ 1) :
    DifferentiableOn ℂ (fun z : ℂ =>
      coefficient (W Λ r (along X Z z.re) (along Y Z z.im)) A) U := by
  apply coeff_holo (fun z hz => (W_sparse h _ _ _ (hb z hz)).main h.big)
  intro D hd
  apply integral_holo (F := fun z : ℂ => term r (along X Z z.re) (along Y Z z.im) D)
    ho (fun z => (term_meas Λ _ _ _ _).aestronglyMeasurable) _ (integrable_const
      (Strain.price r ^ D.card)) (fun z hz => term_bound h _ _ fun i hi => hb _ hz i (hd hi))
  intro x
  apply DifferentiableOn.fun_finsetProd
  intro e he
  simp only [along,← add_assoc]
  exact h.holo _ _ _ ho (fun z hz => hb _ hz _ (hd he))

end Melting.Fine.Scalar.Gas

import Melting.Fine.Strain.Kernel
import Melting.Fine.Strain.Clusters
import Melting.Upper.Site

/-! Site translation on each summand cancels the affine field except
on the components meeting an edge with an exterior endpoint. -/
noncomputable section
open Orientation Real MeasureTheory Finset
open Melting.Upper (link lifts site_shift)
namespace Melting.Fine.Strain

variable {Λ : Region} {r : ℝ}
def rim (Λ : Region) := (edges Λ).filter fun e => ¬ (tail e ∈ Λ ∧ head e ∈ Λ)

def term (r : ℝ) (U : Edge → V) (A : Edges) (z : Disp Λ) :=
  ∏ e ∈ A, small r (link z e + U e)
def W (Λ : Region) (r : ℝ) (U : Edge → V) (A : Edges) :=
  ∫ z in cell Λ, term r U A z
def total (Λ : Region) (r : ℝ) (U : Edge → V) :=
  ∑ A ∈ (edges Λ).powerset, W Λ r U A

lemma term_nonneg (hr : 0 < r) (hu : r ≤ eps/4) (U : Edge → V) (A : Edges) (z : Disp Λ) :
    0 ≤ term r U A z := prod_nonneg fun _ _ => small_nonneg hr hu _

lemma term_le (hr : 0 < r) (hu : r ≤ eps/4) (U : Edge → V) (A : Edges) (z : Disp Λ) :
    term r U A z ≤ (1/65536:ℝ)^A.card := by
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => small_nonneg hr hu _) (fun _ _ => (small_bounds hr hu _).2)

lemma term_int (hr : 0 < r) (hu : r ≤ eps/4) (U : Edge → V) (A : Edges) :
    IntegrableOn (term r U A) (cell Λ) := by
  have hm : Measurable (term (Λ := Λ) r U A) := by
    apply Finset.measurable_fun_prod
    intro e _
    have he : Measurable (fun z : Disp Λ => link z e) := by
      unfold link zeroExtend; split_ifs <;> fun_prop
    exact (small_meas r).comp (he.add measurable_const)
  apply Integrable.of_bound hm.aestronglyMeasurable ((1/65536:ℝ)^A.card)
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (term_nonneg hr hu _ _ _)]
  exact term_le hr hu _ _ _

lemma rare (Λ : Region) (hr : 0 < r) (hu : r ≤ eps/4) : Rare (edges Λ) (W Λ r 0) := by
  refine ⟨fun _ => integral_nonneg (term_nonneg hr hu _ _),?_⟩
  intro A S hs _
  unfold W
  rw [← integral_const_mul]
  refine integral_mono (term_int hr hu _ _) ((term_int hr hu _ _).const_mul _) fun z => ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (term_le hr hu 0 S z)
    (term_nonneg hr hu 0 (A \ S) z))
  rw [mul_comm]; exact (prod_sdiff hs).symm

lemma link_add (u z : Disp Λ) (e) : link (u+z) e = link u e + link z e := by
  have h (x) : zeroExtend (u+z) x = zeroExtend u x + zeroExtend z x := by
    unfold zeroExtend; split <;> simp
  simp only [link,h]; abel

lemma term_shift (U : Edge → V) (A : Edges) (u : Disp Λ) :
    (∫ z in cell Λ, term r U A (u+z)) = W Λ r U A := by
  have hp : Upper.PeriodicSites (fun z : Disp Λ => (term r U A z : ℂ)) := by
    intro m z
    apply congrArg Complex.ofReal
    apply prod_congr rfl
    intro e _
    have h (x) : zeroExtend (lifts Λ m) x = cast (zeroExtend m x) := by
      unfold zeroExtend; split
      · rfl
      · simp [cast]; rfl
    have he : link (lifts Λ m) e = cast (zeroExtend m (head e)-zeroExtend m (tail e)) := by
      simp [link,h,cast]
    rw [link_add,he,add_assoc,add_comm (cast _),small_periodic]
  have hh := site_shift hp u
  rw [integral_complex_ofReal,integral_complex_ofReal] at hh
  exact Complex.ofReal_injective hh

def restrict (B : Edges) (U : Edge → V) (e : Edge) := if e ∈ B then U e else 0

lemma localize {A : Edges} (ha : A ⊆ edges Λ) (l : T → V) (s : ℝ) :
    W Λ r (s • d l) A = W Λ r (s • restrict (touched (rim Λ) A) (d l)) A := by
  classical
  let B := touched (rim Λ) A
  have h := touched_part (rim Λ) A
  let I := {x | ∃ f ∈ B, f ∈ starEdges x}
  let u : Disp Λ := fun i => if i.val ∈ I then 0 else -(s • l i)
  rw [← term_shift _ _ u]
  apply integral_congr_ae
  filter_upwards with z
  apply prod_congr rfl
  intro e he
  have hm (x) (hx : e ∈ starEdges x) : x ∈ I ↔ e ∈ B := by
    refine ⟨?_,fun hb => ⟨e,hb,hx⟩⟩
    rintro ⟨f,hf,hx'⟩
    apply h.2.2 _ he _ hf
    rcases (star_end _ _).mp hx' with rfl|rfl
    · exact mem_union_left _ hx
    · exact mem_union_right _ hx
  have ht := hm _ ((star_end _ _).mpr (.inl rfl))
  have hh := hm _ ((star_end _ _).mpr (.inr rfl))
  rw [link_add]
  change small r (link u e + link z e + s • d l e) =
    small r (link z e + s • restrict B (d l) e)
  by_cases hb : e ∈ B
  · have hz (x) (hx : x ∈ I) : zeroExtend u x = 0 := by
      unfold zeroExtend; split <;> simp [u,hx]
    have heq : link u e = 0 := by rw [link,hz _ (hh.mpr hb),hz _ (ht.mpr hb),sub_zero]
    simp [heq,restrict,hb]
  · have hi : tail e ∈ Λ ∧ head e ∈ Λ :=
      by_contra fun hn => hb (h.2.1 _ he (mem_filter.mpr ⟨ha he,hn⟩))
    have heq : link u e = -(s • d l e) := by
      simp [link,zeroExtend,hi,u,ht,hh,hb,d,smul_sub]; abel
    simp [heq,restrict,hb]

lemma prod_lower {A : Edges} {f g h c : Edge → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hh : ∀ i, 0 ≤ h i) (hc : ∀ i, 0 ≤ c i)
    (hp : ∀ i, (1-c i)*h i^2 ≤ f i*g i) :
    2*(1-∑ i ∈ A, c i) * (∏ i ∈ A, h i) ≤ (∏ i ∈ A, f i) + ∏ i ∈ A, g i := by
  have hn (S : Edges) : 0 ≤ (∏ i ∈ S, f i) * ∏ i ∈ S, g i :=
    mul_nonneg (prod_nonneg fun i _ => hf i) (prod_nonneg fun i _ => hg i)
  have hb : (1-∑ i ∈ A, c i) * (∏ i ∈ A, h i)^2 ≤
      (∏ i ∈ A, f i) * ∏ i ∈ A, g i := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert e S he ih =>
      have ht : 0 ≤ ∑ i ∈ S, c i := sum_nonneg fun i _ => hc i
      by_cases h1 : 1 ≤ c e
      · apply le_trans _ (hn _)
        exact mul_nonpos_of_nonpos_of_nonneg (by rw [sum_insert he]; linarith) (sq_nonneg _)
      rw [sum_insert he,prod_insert he,prod_insert he,prod_insert he,mul_pow,
        mul_mul_mul_comm (f e)]
      apply le_trans _ (mul_le_mul_of_nonneg_right (hp e) (hn S))
      apply le_trans _ (mul_le_mul_of_nonneg_left ih
        (mul_nonneg (by linarith) (sq_nonneg _)))
      rw [mul_mul_mul_comm (1-c e)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [hc e]) (by positivity)
  let t := 1-∑ i ∈ A, c i
  have ht : t ≤ 1 := sub_le_self _ (sum_nonneg fun i _ => hc i)
  have hx := prod_nonneg (s := A) fun i _ => hf i
  have hy := prod_nonneg (s := A) fun i _ => hg i
  have hz := prod_nonneg (s := A) fun i _ => hh i
  rcases le_total t 0 with hn|hn
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by norm_num) hn) hz).trans (add_nonneg hx hy)
  apply (sq_le_sq₀ (mul_nonneg (mul_nonneg (by norm_num) hn) hz) (add_nonneg hx hy)).mp
  have ht' : t^2 ≤ t := by nlinarith
  change t * _ ≤ _ at hb
  linarith only [hb,sq_nonneg ((∏ i ∈ A, f i) - ∏ i ∈ A, g i),
    mul_le_mul_of_nonneg_right ht' (sq_nonneg (∏ i ∈ A, h i))]

def size (x : V) := x.1^2+x.2^2
lemma size_nonneg (x : V) : 0 ≤ size x := by unfold size; positivity
lemma size_smul (s : ℝ) (x : V) : size (s • x) = s^2*size x := by simp [size,mul_pow,mul_add]

lemma W_pair (hr : 0 < r) (hu : r ≤ eps/4) {A : Edges} (ha : A ⊆ edges Λ)
    (l : T → V) {M : ℝ} (hm : ∀ e, size (d l e) ≤ M) (s : ℝ) :
    2*(1-16*s^2*M*(touched (rim Λ) A).card) * W Λ r 0 A ≤
      W Λ r (s • d l) A + W Λ r ((-s) • d l) A := by
  rw [localize ha,localize ha l (-s)]
  let B := touched (rim Λ) A
  let U := s • restrict B (d l)
  let c := fun e => 16*size (U e)
  have hc (e) : 0 ≤ c e := mul_nonneg (by norm_num) (size_nonneg _)
  have hs : (∑ e ∈ A, c e) ≤ 16*s^2*M*B.card := by
    calc
      _ = ∑ e ∈ B, c e := by
        symm
        apply sum_subset (touched_part (rim Λ) A).1
        intro e _ he
        change e ∉ B at he
        simp [c,U,restrict,he,size]
      _ ≤ ∑ _e ∈ B, 16*s^2*M := by
        apply sum_le_sum
        intro e he
        simp only [c,U,Pi.smul_apply,restrict,ite_eq_left he,size_smul,← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hm e) (by positivity)
      _ = _ := by simp [mul_comm]
  unfold W
  rw [← integral_add (term_int hr hu _ _) (term_int hr hu _ _),← integral_const_mul]
  apply integral_mono ((term_int hr hu _ _).const_mul _) ((term_int hr hu _ _).add (term_int hr hu _ _))
  intro z
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hs 1)
    (by norm_num : (0:ℝ) ≤ 2)) (term_nonneg hr hu 0 A z))
  have hp := prod_lower (A := A)
    (f := fun e => small r (link z e+U e)) (g := fun e => small r (link z e+ -U e))
    (h := fun e => small r (link z e))
    (fun _ => small_nonneg hr hu _) (fun _ => small_nonneg hr hu _)
    (fun _ => small_nonneg hr hu _) hc (fun e => small_pair hr hu _ _)
  simpa only [Pi.add_apply,term,Pi.zero_apply,add_zero,neg_smul,Pi.neg_apply,U,B] using hp

theorem total_pair (Λ : Region) (hr : 0 < r) (hu : r ≤ eps/4)
    (l : T → V) {M : ℝ} (hm : ∀ e, size (d l e) ≤ M) (s : ℝ) :
    2*(1-192*s^2*M*(rim Λ).card) * total Λ r 0 ≤
      total Λ r (s • d l) + total Λ r ((-s) • d l) := by
  have hh := sum_le_sum (s := (edges Λ).powerset)
    (fun A hA => W_pair hr hu (mem_powerset.mp hA) l hm s)
  have hM : 0 ≤ M := (size_nonneg _).trans (hm 0)
  have ht := mul_le_mul_of_nonneg_left (touched_mean (rare Λ hr hu) (rim Λ))
    (show 0 ≤ s^2*M by positivity)
  simp only [mul_sub,sub_mul,mul_one,mul_assoc,sum_sub_distrib,sum_add_distrib,
    ← mul_sum] at hh
  unfold total
  linarith only [ht,hh]

end Melting.Fine.Strain

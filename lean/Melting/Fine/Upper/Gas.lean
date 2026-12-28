import Melting.Fine.Upper.Parts
import Melting.Fine.Upper.Scalar

/-! Introduce the displacement of one component at a time. The
sign-reversed component cancels the first-order term. The cost of
the symmetric difference is estimated by removing the component. -/
noncomputable section
open Orientation Finset Real
open Melting.Hot (off split_sum)
open scoped Classical
namespace Melting.Fine.Upper

def length (v : T) := (v.1:ℝ)^2+(v.2:ℝ)^2
lemma length_nn (v) : 0 ≤ length v := by unfold length; positivity
@[simp] lemma length_zero : length 0 = 0 := by simp [length]
@[simp] lemma length_neg (v) : length (-v) = length v := by simp [length]

def price (p : ℝ) (v : T) := exp (-p * length v)
def wt (E : SetE) (p : ℝ) (j : Flow) := ∏ e ∈ E, price p (j e)
def phaseSum (E : SetE) (L : Edge → T → ℝ) (j : Flow) := ∑ e ∈ E, L e (j e)
lemma wt_nn (E p j) : 0 ≤ wt E p j := prod_nonneg fun _ _ => (exp_pos _).le

structure Gas (E : SetE) (p d c : ℝ) (L : Edge → T → ℝ) (K : SetE → ℝ)
    (I : Finset Flow) : Prop where
  bound : ∀ D : Finset T, 0 ∉ D → ∑ v ∈ D, price (p-8) v ≤ c
  small : ∀ A ∈ parts E, ∀ j ∈ I, Piece (occupied E j) A →
    |phaseSum A L j| ≤ K A * ∑ e ∈ A, length (j e)
  alt : ∀ A ∈ parts E, K A ≤ 1 ∨ d ≤ A.card
  odd : ∀ e v, L e (-v) = -L e v
  zero : ∀ e, L e 0 = 0
  inverse : ∀ A j, j ∈ I → Piece (occupied E j) A → flip A j ∈ I
  erase : ∀ A j, j ∈ I → Piece (occupied E j) A → off A j ∈ I

variable {E A : SetE} {p d c a : ℝ} {L : Edge → T → ℝ} {K : SetE → ℝ}
  {I : Finset Flow} {D : Finset SetE}

def val (E : SetE) (p : ℝ) (L : Edge → T → ℝ) (f : ℝ → ℝ) (D : Finset SetE)
    (j : Flow) := wt E p j * f (active E L D j)
def eval (E : SetE) (p : ℝ) (L : Edge → T → ℝ) (f : ℝ → ℝ) (D : Finset SetE)
    (I : Finset Flow) := ∑ j ∈ I, val E p L f D j

lemma wt_flip (E A : SetE) (p : ℝ) (j : Flow) : wt E p (flip A j) = wt E p j := by
  apply prod_congr rfl
  intro e _
  by_cases h : e ∈ A <;> simp [price,flip,h]

lemma wt_remove (h : A ⊆ E) (p : ℝ) (j : Flow) :
    wt E p j * exp (8 * ∑ e ∈ A, length (j e)) =
      (∏ e ∈ A, price (p-8) (j e)) * wt E p (off A j) := by
  unfold wt
  rw [← prod_sdiff h,← prod_sdiff h (f := fun e => price p (off A j e)),
    prod_eq_one (s := A) (f := fun e => price p (off A j e)) (fun e he => by
      simp [off,he,price]),mul_one,mul_comm (∏ e ∈ A, price (p-8) (j e)),
    mul_assoc,mul_sum,exp_sum,← prod_mul_distrib]
  congr 1
  · exact prod_congr rfl fun e he => by rw [off,ite_eq_right (mem_sdiff.mp he).2]
  · exact prod_congr rfl fun e _ => by rw [price,price,← exp_add]; congr 1; ring

lemma Gas.nonneg (h : Gas E p d c L K I) : 0 ≤ c := by simpa using h.bound ∅ (by simp)

lemma Gas.remove (h : Gas E p d c L K I) (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (D : Finset SetE) (A : SetE) :
    (∑ j ∈ I with Piece (occupied E j) A,
      (∏ e ∈ A, price (p-8) (j e)) * val E p L f D (off A j)) ≤
      c^A.card * eval E p L f D I := by
  let J := I.filter fun j => Piece (occupied E j) A
  have hv (j) : 0 ≤ val E p L f D j := mul_nonneg (wt_nn _ _ _) (hf _)
  apply le_trans (split_sum J A (fun _ => price (p-8)) _ (fun _ _ => (exp_pos _).le) hv)
  apply mul_le_mul _ _ (sum_nonneg fun _ _ => hv _) (pow_nonneg h.nonneg _)
  · rw [← prod_const]
    apply prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
    intro e he
    apply h.bound
    intro hn
    obtain ⟨j,hj,hz⟩ := mem_image.mp hn
    exact (mem_filter.mp ((mem_filter.mp hj).2.2.1 he)).2 hz
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => hv _)
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact h.erase A j (mem_filter.mp hj).1 (mem_filter.mp hj).2

def side (rev : Bool) (a d : ℝ) : ℝ → ℝ := if rev then damp a else cap d
lemma side_nn (rev : Bool) (a d x : ℝ) : 0 ≤ side rev a d x := by
  cases rev; exact cap_nn _ _; exact damp_nn _ _

def order {α : Type} (rev : Bool) (x y : α) := if rev then y else x

lemma Gas.step (h : Gas E p d c L K I) (ha : 1 ≤ a) (hA : A ∈ parts E) (hn : A ∉ D)
    (rev : Bool) :
    let f := side rev a d
    let B := order rev D (insert A D)
    let C := order rev (insert A D) D
    eval E p L f C I ≤ exp (K A ^ 2 * c^A.card) * eval E p L f B I := by
  intro f B C
  let J := I.filter fun j => Piece (occupied E j) A
  let g := fun j => val E p L f C j - val E p L f B j
  have hg : eval E p L f C I - eval E p L f B I = ∑ j ∈ J, g j := by
    rw [eval,eval,← sum_sub_distrib]
    symm
    apply sum_subset (filter_subset _ _)
    intro j hj hj'
    have hp : ¬Piece (occupied E j) A := fun H => hj' (mem_filter.mpr ⟨hj,H⟩)
    have he : active E L (insert A D) j = active E L D j := by simp [active,hn,hp]
    cases rev <;> simp [g,val,C,B,order,he]
  have hinj : Function.Injective (flip A) := Function.LeftInverse.injective (flip_flip A)
  have heq : J.image (flip A) = J := by
    have hs : J.image (flip A) ⊆ J := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      obtain ⟨hi,hp⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨h.inverse A k hi hp,by rwa [occ_flip]⟩
    exact eq_of_subset_of_card_le hs (card_image_of_injective _ hinj).symm.le
  have hpair : (∑ j ∈ J, g j) = ∑ j ∈ J, (g j + g (flip A j))/2 := by
    rw [← sum_div,sum_add_distrib,← sum_image hinj.injOn,heq]; ring
  have hb (j) (hj : j ∈ J) :
      (g j + g (flip A j))/2 ≤ K A^2 *
        ((∏ e ∈ A, price (p-8) (j e)) * val E p L f B (off A j)) := by
    obtain ⟨hi,hp⟩ := mem_filter.mp hj
    let x := active E L D j
    let y := phaseSum A L j
    have h₁ : active E L (insert A D) j = x+y := by
      rw [active,sum_insert hn,ite_eq_left hp,add_comm]; rfl
    have h₂ : active E L (insert A D) (flip A j) = x-y := by
      have ht : Piece (occupied E (flip A j)) A := by rwa [occ_flip]
      rw [active,sum_insert hn,ite_eq_left ht,add_comm]
      rw [show (∑ e ∈ A, L e (flip A j e)) = -y by
        unfold y phaseSum
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun e he => by rw [flip,ite_eq_left he,h.odd]]
      exact congrArg (fun t => t + -y) (active_flip hp hn)
    have h₃ : active E L B (off A j) = x := by
      cases rev
      · exact (active_off hp hn).symm
      · exact active_skip hp hn
    let b := ∑ e ∈ A, length (j e)
    have hlen : (A.card : ℝ) ≤ b := by
      rw [← mul_one (A.card:ℝ),← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro e he
      have hz := (mem_filter.mp (hp.2.1 he)).2
      have hu : (1:ℤ) ≤ (j e).1^2 + (j e).2^2 := by
        by_contra! ht
        have h₁ : (j e).1^2 = 0 := by nlinarith [sq_nonneg (j e).2]
        have h₂ : (j e).2^2 = 0 := by nlinarith [sq_nonneg (j e).1]
        exact hz (Prod.ext (sq_eq_zero_iff.mp h₁) (sq_eq_zero_iff.mp h₂))
      unfold length
      exact_mod_cast hu
    have hs := small_step (x := x) ha (le_trans (Nat.cast_nonneg _) hlen)
      (h.small A hA j hi hp) ((h.alt A hA).imp_right (fun h => h.trans hlen)) rev
    have hu := mul_le_mul_of_nonneg_left hs (wt_nn E p j)
    have eq : (g j + g (flip A j))/2 = wt E p j * Diff rev f x y := by
      have hf : active E L D (flip A j) = x := active_flip hp hn
      cases rev <;> simp only [g,val,C,B,order,Bool.false_eq_true,↓reduceIte,h₁,h₂,
        hf,wt_flip,Diff,show active E L D j = x from rfl] <;> ring
    rw [eq,val,h₃,← mul_assoc (∏ e ∈ A, price (p-8) (j e)),
      ← wt_remove (part_mem.mp hA).1]
    exact hu.trans_eq (by change _ * (K A ^2 * exp (8*b) * f x) = _; unfold b; ring)
  have hm := mul_le_mul_of_nonneg_left (h.remove f (side_nn rev a d) B A) (sq_nonneg (K A))
  rw [mul_sum] at hm
  have ht := (sum_le_sum hb).trans hm
  rw [← hpair,← hg] at ht
  have hv : 0 ≤ eval E p L f B I := sum_nonneg fun _ _ =>
    mul_nonneg (wt_nn _ _ _) (side_nn _ _ _ _)
  linarith only [ht,mul_le_mul_of_nonneg_right (add_one_le_exp (K A^2 * c^A.card)) hv]

end Melting.Fine.Upper

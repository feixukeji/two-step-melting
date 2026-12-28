import Melting.StatementFine
import Melting.FlowEstimate

/-! A surviving displacement term must connect each source to the other
source or the exterior. Only components touching a source are counted. -/
noncomputable section
open Orientation Real Finset
namespace Melting.Fine.Pos
open Hot

variable {Λ : Region} {x y : T} {A D : Finset Edge}

lemma depth_le {z : T} (hz : z ∉ Λ) : depth Λ x ≤ radius x z :=
  csInf_le ⟨0, by rintro _ ⟨u,_,rfl⟩; exact sqrt_nonneg _⟩ ⟨z,hz,rfl⟩

/-- Integer shells up to the nearer of the other insertion and the exterior.
This includes the case where the first site itself is exterior. -/
lemma shells (h : Reaches Λ x y D) :
    min (radius x y) (depth Λ x) ≤ D.card := by
  by_contra! ht
  let S := fun i : Fin (D.card+1) => {z | radius x z ≤ (i.val : ℝ)}
  have hi (i : Fin (D.card+1)) : (i.val : ℝ) < min (radius x y) (depth Λ x) :=
    lt_of_le_of_lt (by exact_mod_cast Nat.le_of_lt_succ i.isLt) ht
  have hh (i) : ∃ e : D, Cross (S i) e := by
    obtain ⟨hy,hd⟩ := lt_min_iff.mp (hi i)
    have hs : S i ⊆ ↑Λ := fun _ hz => by_contra fun hn =>
      hd.not_ge ((depth_le hn).trans hz)
    obtain ⟨e,he,hc⟩ := h (S i) hs (by simp [S,radius]) hy.not_ge
    exact ⟨⟨e,he⟩,hc⟩
  choose e he using hh
  have aux (i j : Fin (D.card+1)) (hlt : i < j) : e i ≠ e j := by
    intro hij
    have h₁ := he i
    rw [hij] at h₁
    have h₂ := he j
    let d := (e j).val
    have h₃ := radius_triangle x (tail d) (head d)
    have h₄ := radius_triangle x (head d) (tail d)
    rw [(radius_bond d).2] at h₃
    rw [(radius_bond d).1] at h₄
    have h₅ : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hlt)
    change ¬(radius x (tail d) ≤ (i.val:ℝ) ↔ radius x (head d) ≤ (i.val:ℝ)) at h₁
    change ¬(radius x (tail d) ≤ (j.val:ℝ) ↔ radius x (head d) ≤ (j.val:ℝ)) at h₂
    apply h₂
    by_cases hl : radius x (tail d) ≤ (i.val:ℝ)
    · exact iff_of_true (by linarith) (by linarith)
    · have hr : radius x (head d) ≤ (i.val:ℝ) := by_contra fun hr => h₁ (iff_of_false hl hr)
      exact iff_of_true (by linarith) (by linarith)
  have hinj : Function.Injective e := fun i j heq =>
    le_antisymm (le_of_not_gt fun h => aux j i h heq.symm) (le_of_not_gt fun h => aux i j h heq)
  simpa using Fintype.card_le_of_injective e hinj

lemma part_reaches (hp : IsPart (roots x y ∅) A D) (h : Reaches Λ x y A) :
    Reaches Λ x y D := by
  intro S hs hx hy
  let I := inside x y D
  obtain ⟨e,he,hc⟩ := h (S ∩ I) (fun _ hz => hs hz.1) ⟨hx,.inl rfl⟩ (fun hz => hy hz.1)
  have ht : tail e ∈ I ↔ e ∈ D := separate hp he _ ((star_end _ _).mpr (.inl rfl))
  have hh : head e ∈ I ↔ e ∈ D := separate hp he _ ((star_end _ _).mpr (.inr rfl))
  simp only [Cross,Set.mem_inter_iff,ht,hh] at hc
  have hd : e ∈ D := by by_contra hn; simp [hn] at hc
  exact ⟨e,hd,by simpa only [Cross,hd,and_true] using hc⟩

def survives (Λ : Region) (x y : T) (A : Finset Edge) :=
  Reaches Λ x y A ∧ Reaches Λ y x A

lemma source (h : survives Λ x y A) :
    ∃ D ⊆ A, Rooted neighbors (roots x y ∅) D ∧ separation Λ x y / 2 ≤ D.card := by
  obtain ⟨D,hp,hd⟩ := select (roots x y ∅) A
  refine ⟨D,hp.1,hd,?_⟩
  have hp' : IsPart (roots y x ∅) A D := by simpa only [roots,union_comm (starEdges y)] using hp
  have hx := shells (part_reaches hp h.1)
  have hy := shells (part_reaches hp' h.2)
  have he : radius y x = radius x y := by
    unfold radius
    rw [← neg_sub (lat x) (lat y)]
    simp only [Orientation.sq,dot,Prod.fst_neg,Prod.snd_neg,neg_mul_neg]
  rw [he] at hy
  have h₁ : separation Λ x y ≤ radius x y := min_le_left _ _
  have h₂ : separation Λ x y ≤ depth Λ x + depth Λ y := min_le_right _ _
  rcases min_le_iff.mp hx with hx|hx <;> rcases min_le_iff.mp hy with hy|hy <;>
    linarith [Nat.cast_nonneg (α := ℝ) D.card]

def activity (t : ℝ) := (1/32768 : ℝ) * exp (-t)
def upper (t : ℝ) (Λ : Region) (x y : T) :=
  (2^12 * 6 : ℝ) * exp (-t * (separation Λ x y / 2))

lemma sum_components {t : ℝ} (ht : 0 ≤ t) (I : Finset (Finset Edge))
    (hi : ∀ D ∈ I, Rooted neighbors (roots x y ∅) D ∧ separation Λ x y / 2 ≤ D.card) :
    ∑ D ∈ I, activity t ^ D.card ≤ upper t Λ x y := by
  have hc : (roots x y ∅).card ≤ 12 := by
    rw [roots,union_empty]
    exact (card_union_le _ _).trans (by rw [star_size,star_size])
  have hs := rooted_sum (D := roots x y ∅) (by norm_num : (0:ℝ) ≤ 1/32768)
    le_rfl I (r := 0) (fun D hD => ⟨(hi D hD).1,by positivity⟩)
  rw [mul_zero,exp_zero,mul_one] at hs
  apply le_trans _ (mul_le_mul_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hc) (by norm_num))) (exp_nonneg _))
  rw [sum_mul]
  apply sum_le_sum
  intro D hd
  rw [activity,mul_pow,← exp_nat_mul,mul_comm (D.card : ℝ)]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (hi D hd).2 (neg_nonpos.mpr ht))) (by positivity)

/-- Removing a prescribed component is injective on supersets of it.
The remaining positive terms are bounded by the original product. -/
lemma remove_component (f : Edge → ℝ) {c : ℝ} (hf : ∀ e, 0 ≤ f e) (hu : ∀ e, f e ≤ c)
    (I : Finset (Finset Edge)) (hI : ∀ S ∈ I, D ⊆ S ∧ S ⊆ A) :
    (∑ S ∈ I, ∏ e ∈ S, f e) ≤ c ^ D.card * ∏ e ∈ A, (1 + f e) := by
  let rem := fun S : Finset Edge => S \ D
  have hi : Set.InjOn rem ↑I := by
    intro S hS T hT he
    have h := congrArg (fun R => R ∪ D) he
    simpa only [rem,sdiff_union_of_subset (hI S hS).1,sdiff_union_of_subset (hI T hT).1] using h
  have sub : I.image rem ⊆ A.powerset := by
    intro S hS
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hS
    exact mem_powerset.mpr (sdiff_subset.trans (hI T hT).2)
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun S => ∏ e ∈ S, f e) sub
    (fun _ _ _ => prod_nonneg fun _ _ => hf _)
  rw [sum_image hi,← prod_one_add] at hs
  have hd : ∏ e ∈ D, f e ≤ c^D.card := by
    simpa only [prod_const] using prod_le_prod₀ (s := D) (fun e _ => hf e) (fun e _ => hu e)
  apply le_trans _ (mul_le_mul hd hs (sum_nonneg fun _ _ => prod_nonneg fun _ _ => hf _)
    ((prod_nonneg fun _ _ => hf _).trans hd))
  rw [mul_sum]
  exact sum_le_sum fun S hS => by rw [mul_comm,show rem S = S \ D from rfl,prod_sdiff (hI S hS).1]

theorem support_bound {t : ℝ} (ht : 0 ≤ t) (f : Edge → ℝ)
    (hf : ∀ e, 0 ≤ f e) (hu : ∀ e, f e ≤ activity t)
    (I : Finset (Finset Edge)) (hi : ∀ S ∈ I, S ⊆ A ∧ survives Λ x y S) :
    (∑ S ∈ I, ∏ e ∈ S, f e) ≤ upper t Λ x y * ∏ e ∈ A, (1 + f e) := by
  choose! B hB hm hs using fun S (h : S ∈ I) => source (hi S h).2
  have hh : (I : Set (Finset Edge)).MapsTo B (I.image B) := fun _ h => mem_image_of_mem _ h
  have hsum : (∑ D ∈ I.image B, activity t ^ D.card) ≤ upper t Λ x y := by
    apply sum_components ht
    intro D hd
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hd
    exact ⟨hm S hS,hs S hS⟩
  rw [← sum_fiberwise_of_maps_to hh]
  apply le_trans _ (mul_le_mul_of_nonneg_right hsum
    (prod_nonneg fun e _ => add_nonneg zero_le_one (hf e)))
  rw [sum_mul]
  apply sum_le_sum
  intro D _
  apply remove_component f hf hu
  intro S hS
  obtain ⟨hI,rfl⟩ := mem_filter.mp hS
  exact ⟨hB S hI,(hi S hI).1⟩

end Melting.Fine.Pos

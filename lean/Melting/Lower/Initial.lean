import Melting.Lower.Label

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

open Orientation.Joint (triad)


def point (f : Face) (a : Label) (K : ℝ) : Block :=
  ⟨{f},fun g => if g = f then a else 0,K,0⟩

lemma point_tight (f : Face) (a : Label) (K : ℝ) : tight (point f a K) := by
  intro g hg
  simp [point] at hg ⊢
  simp [hg]

def packing (B : Finset Block) := (B : Set Block).PairwiseDisjoint Block.S

lemma packing_insert {B : Finset Block} {b : Block} (hB : packing B)
    (hd : apart b B) : packing (insert b B) := by
  intro x hx y hy hn
  rcases mem_insert.mp hx with hx₁ | hx₁ <;> rcases mem_insert.mp hy with hy₁ | hy₁
  · exact (hn (hx₁.trans hy₁.symm)).elim
  · rw [hx₁]; exact hd _ hy₁
  · rw [hy₁]; exact (hd _ hx₁).symm
  · exact hB hx₁ hy₁ hn

def clear (D : Finset Face) (q : Charges) (f : Face) := if f ∈ D then (0:Label) else q f

lemma gas_vacant {B : Finset Block} {f : Face} (hv : ∀ b ∈ B, f ∉ b.S) (q : Charges) :
    gas B q = spike 0 (q f) * gas B (clear {f} q) := by
  by_cases h : q f = 0
  · have he : clear {f} q = q := by
      funext g
      by_cases hg : g = f <;> simp [clear,hg,h]
    simp [he,h,spike]
  have hr : remQ B q ≠ 0 := by
    intro hh
    have he := congrFun hh f
    rw [remQ,Pi.sub_apply,Finset.sum_apply,sum_eq_zero (fun b hb => by simp [hv b hb])] at he
    exact h (by simpa using he)
  simp [gas,spike,hr,h]

lemma gas_point {B : Finset Block} {f : Face} (hv : ∀ b ∈ B, f ∉ b.S)
    (a : Label) (K : ℝ) (q : Charges) :
    gas (insert (point f a K) B) q = triad a K (q f) * gas B (clear {f} q) := by
  have hn : point f a K ∉ B := fun h => hv _ h (by simp [point])
  have hd : apart (point f a K) B := fun b hb => by simpa [point] using hv b hb
  have he : clear {f} (q - (point f a K).q) = clear {f} q := by
    funext g; by_cases hg : g = f <;> simp [clear,point,hg]
  have he' : clear {f} (q + (point f a K).q) = clear {f} q := by
    funext g; by_cases hg : g = f <;> simp [clear,point,hg]
  rw [gas_insert (point_tight _ _ _) hd hn,act,gas_vacant hv q,
    gas_vacant hv (q-_),gas_vacant hv (q+_),he,he']
  simp only [point,Pi.sub_apply,Pi.add_apply,↓reduceIte,triad,spike,sub_eq_zero,
    add_eq_zero_iff_eq_neg]
  ring

variable [d₀ : Regime] {F : Finset Face} {N : ℕ} {p : Frame F N} {r K D : ℝ}

structure Choices where
  pool : Finset Label
  zero_mem : 0 ∈ pool
  symm : ∀ m, -m ∈ pool ↔ m ∈ pool
  good : ∀ m ∈ pool, Allowed m

def onsite (K D : ℝ) (A : Choices) (f : Face) (m : Label) :=
  if m ∈ A.pool then exp (-penalty K D f m) else 0

lemma local_mixture (K D : ℝ) (A : Choices) (f : Face) (m : Label) :
    onsite K D A f m = (1 - ∑ a ∈ A.pool.erase 0, levy f a) * spike 0 m +
      ∑ a ∈ A.pool.erase 0, levy f a * triad a (coeff K D f a) m := by
  let g := fun a => exp (-penalty K D f a)
  have he (a : Label) : levy f a * triad a (coeff K D f a) m =
      levy f a * spike 0 m + (g a / 2 * spike a m + g a / 2 * spike a (-m)) := by
    have ht := (levy_pos f a).ne'
    have h : spike (-a) m = spike a (-m) := by simp [spike,neg_eq_iff_eq_neg]
    rw [triad,h,coeff]
    unfold g
    field_simp
  have hn : g (-m) = g m := by simp [g,penalty,lattice_square]
  have hsum (S : Finset Label) (x : Label) :
      ∑ a ∈ S, g a / 2 * spike a x = if x ∈ S then g x / 2 else 0 := by simp [spike]
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,hsum,hsum,hn]
  by_cases hm : m = 0
  · subst m
    simp [onsite,A.zero_mem,spike,penalty]
  by_cases hd : m ∈ A.pool <;> simp [onsite,spike,hm,hd,A.symm,g]

def mixed (K D : ℝ) (A : Choices) (S : Finset Face) (B : Finset Block) (q : Charges) :=
  (∏ f ∈ S, onsite K D A f (q f)) * gas B (clear S q)

lemma mixture_step (K D : ℝ) (A : Choices) (S : Finset Face)
    (B : Finset Block) {f : Face} (hf : f ∉ S) (hv : ∀ b ∈ B, f ∉ b.S) :
    mixed K D A (insert f S) B =
      (1 - ∑ a ∈ A.pool.erase 0, levy f a) • mixed K D A S B +
      ∑ a ∈ A.pool.erase 0, levy f a •
        mixed K D A S (insert (point f a (coeff K D f a)) B) := by
  funext q
  have hc : clear {f} (clear S q) = clear (insert f S) q := by
    funext g; by_cases hg : g = f <;> simp [clear,hg]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,mixed,prod_insert hf,
    gas_point hv]
  rw [gas_vacant hv (clear S q),hc,show clear S q f = q f by simp [clear,hf],
    local_mixture K D A f,add_mul,add_mul,
    sum_mul,sum_mul]
  congr 1
  · simp only [onsite]; ring
  · exact sum_congr rfl fun a _ => by simp only [onsite]; ring

def initial (F : Finset Face) (K D : ℝ) (b : Block) :=
  ∃ f ∈ F, ∃ a : Label, a ≠ 0 ∧ Allowed a ∧ b = point f a (coeff K D f a)

lemma expand_sites (A : Choices)
    (ha : ∀ B : Finset Block, packing B → (∀ b ∈ B, initial F K D b) →
      accepts p r (gas B))
    (S : Finset Face) (hd : S ⊆ F) (B : Finset Block) (hp : packing B)
    (hb : ∀ b ∈ B, initial F K D b) (hv : ∀ b ∈ B, Disjoint S b.S) :
    accepts p r (mixed K D A S B) := by
  induction S using Finset.induction_on generalizing B with
  | empty =>
    have he : clear ∅ = id := by funext q f; simp [clear]
    simpa [show mixed K D A ∅ B = gas B by funext q; simp [mixed,he]] using ha B hp hb
  | @insert f S hf ih =>
    have hs : S ⊆ F := (subset_insert _ _).trans hd
    have hv' (b : Block) (h' : b ∈ B) : f ∉ b.S :=
      disjoint_left.mp (hv b h') (mem_insert_self _ _)
    have hx (b : Block) (h' : b ∈ B) : Disjoint S b.S :=
      Disjoint.mono_left (subset_insert _ _) (hv b h')
    rw [mixture_step K D A S B hf hv']
    apply accepts.add ((ih hs B hp hb hx).scale (sub_nonneg.mpr (levy_sum _ _)))
    apply accepts.sum
    intro a hh
    apply accepts.scale _ (levy_pos _ _).le
    apply ih hs
    · exact packing_insert hp fun b h' => by simpa [point] using hv' b h'
    · intro b h'
      rcases mem_insert.mp h' with rfl | h'
      · exact ⟨f,hd (mem_insert_self _ _),a,(mem_erase.mp hh).1,A.good a (mem_erase.mp hh).2,rfl⟩
      exact hb _ h'
    · intro b h'
      rcases mem_insert.mp h' with rfl | h'
      · simpa [point] using hf
      exact hx _ h'


theorem initial_comparison (ha : ∀ B : Finset Block, packing B →
      (∀ b ∈ B, initial F K D b) → accepts p r (gas B)) :
    accepts p r (fun q => ∏ f ∈ F, exp (-penalty K D f (q f))) := by
  let U := (univ : Finset (Fin N × Fin N)).biUnion
    fun ij => F.image (p.q ij.1 - p.q ij.2)
  have hm (x : Label) (hx : x ∈ U) : Allowed x := by
    obtain ⟨⟨i,j⟩,_,hh⟩ := mem_biUnion.mp hx
    obtain ⟨f,_,rfl⟩ := mem_image.mp hh
    intro he
    simp [p.allow i f he,p.allow j f he]
  let A : Choices := ⟨insert 0 (U ∪ U.image Neg.neg), by simp, by
    intro m
    have eq (y : Label) : y ∈ U.image Neg.neg ↔ -y ∈ U := by
      constructor
      · intro h
        obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        simpa
      · intro h
        exact mem_image.mpr ⟨_,h,neg_neg y⟩
    simp only [mem_insert,mem_union,eq,neg_neg,neg_eq_zero,or_comm], by
    intro m h
    rcases mem_insert.mp h with rfl|h
    · exact fun _ => rfl
    rcases mem_union.mp h with h|h
    · exact hm m h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact fun he => by simp [hm x hx he]⟩
  apply (expand_sites A ha F (Subset.refl _) ∅ (by simp [packing]) (by simp) (by simp)).congr
  intro i j
  have hc : clear F (p.q i - p.q j) = 0 := by
    funext f; by_cases hf : f ∈ F <;> simp [clear,hf,p.outside i f,p.outside j f]
  simp only [mixed,hc,show gas ∅ 0 = 1 by simp [gas,factors,spike,remQ],mul_one]
  apply prod_congr rfl
  intro f hf
  apply ite_eq_left
  exact mem_insert_of_mem (mem_union_left _ (mem_biUnion.mpr
    ⟨(i,j),mem_univ _,mem_image_of_mem _ hf⟩))
end Melting.Lower

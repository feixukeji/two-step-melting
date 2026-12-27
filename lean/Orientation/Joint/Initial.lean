import Orientation.Joint.Blocks

/-! Expand the retained one-site weights without choosing an ordering of the faces. -/
noncomputable section
open Real Finset
open scoped Classical
namespace Orientation.Joint

def point (f : Face) (a : T) (K : ℝ) : Block :=
  ⟨{f},fun g => if g = f then a else 0,K,0⟩

lemma point_tight (f : Face) (a : T) (K : ℝ) : tight (point f a K) := by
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

def clear (D : Finset Face) (q : Charges) (f : Face) := if f ∈ D then (0:T) else q f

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
    (a : T) (K : ℝ) (q : Charges) :
    gas (insert (point f a K) B) q = pairAtom a K (q f) * gas B (clear {f} q) := by
  have hn : point f a K ∉ B := fun h => hv _ h (by simp [point])
  have hd : apart (point f a K) B := fun b hb => by simpa [point] using hv b hb
  have he : clear {f} (q - (point f a K).q) = clear {f} q := by
    funext g; by_cases hg : g = f <;> simp [clear,point,hg]
  have he' : clear {f} (q + (point f a K).q) = clear {f} q := by
    funext g; by_cases hg : g = f <;> simp [clear,point,hg]
  rw [gas_insert (point_tight _ _ _) hd hn,act,gas_vacant hv q,
    gas_vacant hv (q-_),gas_vacant hv (q+_),he,he']
  simp only [point,Pi.sub_apply,Pi.add_apply,↓reduceIte,pairAtom,spike,sub_eq_zero,
    add_eq_zero_iff_eq_neg]
  ring

variable {Λ : Region} {N : ℕ} {p : Fin N → Sample Λ} {s : Edge → ℝ}
  {h : Face → V} {β w₀ r : ℝ} {w : Core}

lemma accepts.sum {ι : Type} (D : Finset ι) (g : ι → Charges → ℝ)
    (hg : ∀ i ∈ D, accepts p s h β r (g i)) : accepts p s h β r (∑ i ∈ D, g i) := by
  unfold accepts at *
  simp only [Finset.sum_apply,mul_sum]
  exact Compare.sum D _ hg

def mixed (w : Core) (β : ℝ) (n : ℕ) (D : Finset Face) (B : Finset Block) (q : Charges) :=
  (∏ f ∈ D, onsite w β (alphabet n) (q f)) * gas B (clear D q)

lemma mixture_step (hw : admissibleCore w₀ w) (β : ℝ) (n : ℕ) (D : Finset Face)
    (B : Finset Block) {f : Face} (hf : f ∉ D) (hv : ∀ b ∈ B, f ∉ b.S) :
    mixed w β n (insert f D) B =
      (1 - ∑ a ∈ (alphabet n).erase 0, ticket a) • mixed w β n D B +
      ∑ a ∈ (alphabet n).erase 0, ticket a •
        mixed w β n D (insert (point f a (localK w β a)) B) := by
  funext q
  have hc : clear {f} (clear D q) = clear (insert f D) q := by
    funext g; by_cases hg : g = f <;> simp [clear,hg]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,mixed,prod_insert hf,
    gas_point hv]
  rw [gas_vacant hv (clear D q),hc,show clear D q f = q f by simp [clear,hf],
    onsite,local_mixture hw β _ (alphabet_zero n) (alphabet_neg n),add_mul,add_mul,
    sum_mul,sum_mul]
  congr 1
  · simp only [onsite]; ring
  · exact sum_congr rfl fun a _ => by simp only [onsite]; ring

def initial (F : Finset Face) (w : Core) (β : ℝ) (b : Block) :=
  ∃ f ∈ F, ∃ a : T, a ≠ 0 ∧ b = point f a (localK w β a)

lemma expand_sites (hw : admissibleCore w₀ w) (n : ℕ)
    (ha : ∀ B : Finset Block, packing B → (∀ b ∈ B, initial (faces Λ) w β b) →
      accepts p s h β r (gas B))
    (D : Finset Face) (hd : D ⊆ faces Λ) (B : Finset Block) (hp : packing B)
    (hb : ∀ b ∈ B, initial (faces Λ) w β b) (hv : ∀ b ∈ B, Disjoint D b.S) :
    accepts p s h β r (mixed w β n D B) := by
  induction D using Finset.induction_on generalizing B with
  | empty =>
    have he : clear ∅ = id := by funext q f; simp [clear]
    simpa [show mixed w β n ∅ B = gas B by funext q; simp [mixed,he]] using ha B hp hb
  | @insert f D hf ih =>
    have hs : D ⊆ faces Λ := (subset_insert _ _).trans hd
    have hv' (b : Block) (h' : b ∈ B) : f ∉ b.S :=
      disjoint_left.mp (hv b h') (mem_insert_self _ _)
    have hx (b : Block) (h' : b ∈ B) : Disjoint D b.S :=
      Disjoint.mono_left (subset_insert _ _) (hv b h')
    rw [mixture_step hw β n D B hf hv']
    apply accepts.add ((ih hs B hp hb hx).scale (sub_nonneg.mpr (ticket_sum _)))
    apply accepts.sum
    intro a hh
    apply accepts.scale _ (ticket_pos _).le
    apply ih hs
    · exact packing_insert hp fun b h' => by simpa [point] using hv' b h'
    · intro b h'
      rcases mem_insert.mp h' with rfl | h'
      · exact ⟨f,hd (mem_insert_self _ _),a,(mem_erase.mp hh).1,rfl⟩
      exact hb _ h'
    · intro b h'
      rcases mem_insert.mp h' with rfl | h'
      · simpa [point] using hf
      exact hx _ h'

lemma charge_outside (p : Sample Λ) (f : Face) (hf : f ∉ faces Λ) : charge p f = 0 := by
  apply inactive_curl (fill Λ 0 p).2 _ _ hf
  exact fun e he => by simp [fill,he]

lemma charge_neutral (p : Sample Λ) : ∑ f ∈ faces Λ, charge p f = 0 := by
  have hs : Function.HasFiniteSupport (fill Λ 0 p).2 :=
    (edges Λ).finite_toSet.subset fun e he => by_contra fun h => he (by change e ∉ edges Λ at h; simp [fill,h])
  have hh : ∑ᶠ f, charge p f = 0 := sum_curl hs
  rw [finsum_eq_sum_of_support_subset _ (s := faces Λ)] at hh
  · exact hh
  · exact fun f hf => by_contra fun hn => hf (charge_outside p f hn)

theorem initial_comparison (hw : admissibleCore w₀ w) (n : ℕ)
    (ha : ∀ B : Finset Block, packing B → (∀ b ∈ B, initial (faces Λ) w β b) →
      accepts p s h β r (gas B)) :
    accepts p s h β r (fun q => ∏ f ∈ faces Λ, onsite w β (alphabet n) (q f)) := by
  apply (expand_sites hw n ha (faces Λ) (Subset.refl _) ∅
    (by simp [packing]) (by simp) (by simp)).congr
  intro x
  have hc : clear (faces Λ) (charge x) = 0 := by
    funext f; by_cases hf : f ∈ faces Λ <;> simp [clear,hf,charge_outside x f]
  simp [mixed,hc,gas,factors,spike,remQ]

end Orientation.Joint

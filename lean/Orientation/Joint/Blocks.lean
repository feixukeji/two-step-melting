import Orientation.Joint.Endpoint

/-! Primal form of the separation identity. A block acts by convolution
with a measure on three charges, with no independence assumption. -/
noncomputable section
open Real Finset
open scoped Classical
namespace Orientation.Joint

structure Block where
  S : Finset Face
  q : Charges
  K : ℝ
  fee : ℕ

def restrictQ (S : Finset Face) : Charges →+ Charges where
  toFun q f := if f ∈ S then q f else 0
  map_zero' := by funext f; simp
  map_add' q r := by funext f; split <;> simp_all

@[simp] lemma restrictQ_apply (S : Finset Face) (q : Charges) (f : Face) :
    restrictQ S q f = if f ∈ S then q f else 0 := rfl

def tight (b : Block) : Prop := ∀ f, f ∉ b.S → b.q f = 0
def apart (b : Block) (B : Finset Block) := ∀ c ∈ B, Disjoint b.S c.S

def remQ (B : Finset Block) (q : Charges) := q - ∑ b ∈ B, restrictQ b.S q
def factors (B : Finset Block) (q : Charges) :=
  ∏ b ∈ B, triad b.q b.K (restrictQ b.S q)
def gas (B : Finset Block) (q : Charges) := spike 0 (remQ B q) * factors B q

lemma gas_eq (B : Finset Block) :
    gas B = productWeight (fun b : ↥B => b.val.q) (fun b => restrictQ b.val.S)
      (fun b => b.val.K) := by
  funext q
  unfold gas productWeight factors remQ residue
  rw [Finset.sum_subtype B (fun _ => Iff.rfl) (fun b => restrictQ b.S q),
    Finset.prod_subtype B (fun _ => Iff.rfl) (fun b => triad b.q b.K (restrictQ b.S q))]

def act (b : Block) (v : Charges → ℝ) (q : Charges) :=
  v q + b.K/2 * (v (q-b.q) + v (q+b.q))

lemma restrictQ_fixed {b : Block} (hb : tight b) : restrictQ b.S b.q = b.q := by
  funext f; simp only [restrictQ_apply]; split
  · rfl
  next h => exact (hb f h).symm

lemma restrictQ_other {b c : Block} (hb : tight b) (hd : Disjoint b.S c.S) :
    restrictQ c.S b.q = 0 := by
  funext f
  simp only [restrictQ_apply,Pi.zero_apply]
  split
  next h => exact hb f (disjoint_right.mp hd h)
  · rfl

lemma restrict_rem {b : Block} {B : Finset Block} (hd : apart b B) (q : Charges) :
    restrictQ b.S (remQ B q) = restrictQ b.S q := by
  rw [remQ,map_sub,map_sum]
  have he (c : Block) (hc : c ∈ B) : restrictQ b.S (restrictQ c.S q) = 0 := by
    funext f
    by_cases h : f ∈ b.S
    · simp [h,disjoint_left.mp (hd c hc) h]
    · simp [h]
  rw [sum_eq_zero he,sub_zero]

private lemma spike_split {S : Finset Face} (r x : Charges) (hx : restrictQ S x = x) :
    spike 0 (r-x) = spike 0 (r-restrictQ S r) * spike x (restrictQ S r) := by
  by_cases h : r = x
  · simp [h,hx,spike]
  by_cases hr : r = restrictQ S r
  · have he : restrictQ S r ≠ x := fun ht => h (hr.trans ht)
    simp [spike,sub_eq_zero,h,he]
  simp [spike,sub_eq_zero,h,hr]

lemma gas_insert {b : Block} {B : Finset Block} (hb : tight b) (hd : apart b B) (hn : b ∉ B) :
    gas (insert b B) = act b (gas B) := by
  funext q
  have he (x : Charges) (hx : restrictQ b.S x = x) (hy : ∀ c ∈ B, restrictQ c.S x = 0) :
      gas B (q-x) = spike 0 (remQ B q - restrictQ b.S q) *
        spike x (restrictQ b.S q) * factors B q := by
    have h' (c : Block) (hc : c ∈ B) : restrictQ c.S (q-x) = restrictQ c.S q := by
      rw [map_sub,hy c hc,sub_zero]
    have hr : remQ B (q-x) = remQ B q - x := by
      unfold remQ
      rw [sum_congr rfl h']
      abel
    have hf : factors B (q-x) = factors B q :=
      prod_congr rfl fun c hc => by rw [h' c hc]
    rw [gas,hr,hf,spike_split (remQ B q) x hx,restrict_rem hd]
  have hp := he b.q (restrictQ_fixed hb) (fun c hc => restrictQ_other hb (hd c hc))
  have hm := he (-b.q) (by rw [map_neg,restrictQ_fixed hb])
    (fun c hc => by rw [map_neg,restrictQ_other hb (hd c hc),neg_zero])
  have hz := he 0 (map_zero _) (fun _ _ => map_zero _)
  rw [sub_zero] at hz
  rw [sub_neg_eq_add] at hm
  have hi : remQ (insert b B) q = remQ B q - restrictQ b.S q := by
    rw [remQ,remQ,sum_insert hn]; abel
  rw [gas,hi,factors,prod_insert hn,act,hz,hp,hm]
  unfold factors triad
  ring

namespace Block
def keep (b : Block) : Block := { b with K := 3*b.K, fee := b.fee+1 }
def join (b c : Block) (ε : Bool) : Block :=
  ⟨b.S ∪ c.S, b.q + (if ε then c.q else -c.q),3*b.K*c.K,b.fee+c.fee+1⟩

theorem convex (b c : Block) (v : Charges → ℝ) :
    act b (act c v) =
      (1/3 : ℝ) • act b.keep v + (1/3 : ℝ) • act c.keep v +
      (1/6 : ℝ) • (act (b.join c true) v + act (b.join c false) v) := by
  funext q
  simp only [act,keep,join,Bool.false_eq_true,↓reduceIte,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [show q-b.q-c.q = q-(b.q+c.q) by abel,show q-b.q+c.q = q-(b.q+ -c.q) by abel,
    show q+b.q-c.q = q+(b.q+ -c.q) by abel,add_assoc q b.q c.q]
  ring

end Block
end Orientation.Joint

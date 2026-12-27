import Melting.RightInverse
import Melting.BondMean

noncomputable section
open Orientation Finset Real
namespace Melting.Hot

def shiftField (x : T) (z : Field) : Field :=
  (fun e => z.1 (e.1-x,e.2),fun e => z.2 (e.1-x,e.2))

lemma q_translate (x : T) (z : Field) (f : Face) :
    qmap (shiftField x z) f = qmap z (f.1-x,f.2) := by
  have hd (e : Edge) : head e = head (e.1-x,e.2) + x := by
    simp only [head]; split <;> abel
  have hb : base f = base (f.1-x,f.2) + x := by
    simp only [base]; split <;> abel
  have h (e : Edge) :
      (shiftField x z).1 e - (shiftField x z).2 e • head e =
      z.1 (e.1-x,e.2) - z.2 (e.1-x,e.2) • head (e.1-x,e.2) - z.2 (e.1-x,e.2) • x := by
    rw [hd e,smul_add,← sub_sub]; rfl
  change qrow _ _ = qrow _ _
  rw [qrow,hb,qrow]
  simp only [curl,h]
  simp only [shiftField,show f.1+a-x=f.1-x+a by abel,
    show f.1+b-x=f.1-x+b by abel]
  split <;> simp only [smul_add,sub_smul,add_smul] <;> abel

def locField (z : Field) (e : Edge) : Offset :=
  castLabel (-z.1 e,z.2 e)

lemma uniform_local : ∃ K : ℝ, 0 < K ∧ ∀ x : T, ∀ f ∈ starFaces x,
    ∀ y ∈ ({a,b} : Finset T), ∃ z : Field, On x z ∧ qmap z = atom f y ∧
      ∀ e, sq3 (locField z e) ≤ K := by
  let D := starFaces 0 ×ˢ ({a,b} : Finset T)
  choose! Z hz hq using fun i (hi : i ∈ D) => local_inverse 0 i.2 i.1 (mem_product.mp hi).1
  let K := 1 + ∑ i ∈ D, ∑ e ∈ starEdges 0, sq3 (locField (Z i) e)
  have hp (z : Offset) : 0 ≤ sq3 z := by unfold sq3; positivity
  have hk : 0 < K := add_pos_of_pos_of_nonneg one_pos
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hp _)
  refine ⟨K,hk,?_⟩
  rintro x ⟨t,l⟩ hf y hy
  have ht (i : T) (c : Bool) :
      ((i,c) ∈ starFaces x) ↔ ((i-x,c) ∈ starFaces 0) := by
    simp only [starFaces,mem_insert,mem_singleton,Prod.mk.injEq,sub_eq_iff_eq_add]
    simp [sub_eq_iff_eq_add] <;> grind
  let i := ((t-x,l),y)
  have hi : i ∈ D := mem_product.mpr ⟨(ht t l).mp hf,hy⟩
  have he (e : Edge) : (e.1-x,e.2) ∈ starEdges 0 ↔ e ∈ starEdges x := by
    obtain ⟨z,k⟩ := e
    simp only [starEdges,mem_insert,mem_singleton,Prod.mk.injEq,sub_eq_iff_eq_add]
    simp [sub_eq_iff_eq_add] <;> grind
  refine ⟨shiftField x (Z i),?_,?_,?_⟩
  · intro e hn; exact hz i hi _ (mt (he e).mp hn)
  · funext g; obtain ⟨g,c⟩ := g
    rw [q_translate,hq i hi]
    simp [i,atom,Pi.single_apply]
  · intro e
    let j : Edge := (e.1-x,e.2)
    change sq3 (locField (Z i) j) ≤ K
    by_cases hj : j ∈ starEdges 0
    · have h₁ := single_le_sum (f := fun e => sq3 (locField (Z i) e)) (fun _ _ => hp _) hj
      have h₂ := single_le_sum (f := fun i => ∑ e ∈ starEdges 0, sq3 (locField (Z i) e))
        (fun _ _ => sum_nonneg fun _ _ => hp _) hi
      exact h₁.trans (h₂.trans (le_add_of_nonneg_left zero_le_one))
    · obtain ⟨h₁,h₂⟩ := hz i hi j hj
      simpa [locField,castLabel,h₁,h₂,sq3] using hk.le

variable (Λ : Region)

structure Template (Λ : Region) (K : ℝ) where
  pivot : ↥(faces Λ) → T
  in_box : ∀ i, pivot i ∈ Λ
  incident : ∀ i, i.val ∈ starFaces (pivot i)
  U : ↥(faces Λ) → Field
  V' : ↥(faces Λ) → Field
  left : ∀ i, On (pivot i) (U i) ∧ qmap (U i) = atom i.val a ∧
    ∀ e, sq3 (locField (U i) e) ≤ K
  right : ∀ i, On (pivot i) (V' i) ∧ qmap (V' i) = atom i.val b ∧
    ∀ e, sq3 (locField (V' i) e) ≤ K

theorem templates : ∃ K : ℝ, 0 < K ∧ ∀ Λ : Region, Nonempty (Template Λ K) := by
  obtain ⟨K,hk,h⟩ := uniform_local
  refine ⟨K,hk,?_⟩
  intro Λ
  choose x hx using fun i : ↥(faces Λ) => mem_biUnion.mp i.property
  choose U hu using fun i => h (x i) i.val (hx i).2 a (by simp)
  choose V hv using fun i => h (x i) i.val (hx i).2 b (by simp)
  exact ⟨⟨x,fun i => (hx i).1,fun i => (hx i).2,U,V,hu,hv⟩⟩

abbrev RealCharges (Λ : Region) := ↥(faces Λ) → V
variable {Λ} {K : ℝ}
namespace Template

variable (T₀ : Template Λ K)

def liftInt (y : Charges Λ) : Field :=
  ∑ f, ((y f).1 • T₀.U f + (y f).2 • T₀.V' f)
def liftReal : RealCharges Λ →ₗ[ℝ] Bonds Λ where
  toFun y e := ∑ f, ((y f).1 • locField (T₀.U f) e + (y f).2 • locField (T₀.V' f) e)
  map_add' y z := by
    funext e
    simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add,add_smul,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by abel
  map_smul' t y := by
    funext e
    simp [Finset.smul_sum,smul_add,mul_smul]

lemma right_inv (y : Charges Λ) : qBox Λ (T₀.liftInt y) = y := by
  have h (f : ↥(faces Λ)) : qmap ((y f).1 • T₀.U f + (y f).2 • T₀.V' f) = atom f.val (y f) := by
    rw [map_add,map_zsmul,map_zsmul,(T₀.left f).2.1,(T₀.right f).2.1]
    funext g; by_cases hg : g = f.val
    · subst g; ext <;> simp [atom,a,b]
    · simp [atom,hg]
  funext g
  change qmap (T₀.liftInt y) g.val = y g
  rw [liftInt,map_sum,sum_congr rfl (fun f _ => h f),Finset.sum_apply,sum_eq_single g]
  · simp [atom]
  · intro f _ hn; simp [atom,show g.val ≠ f.val from fun he => hn (Subtype.ext he.symm)]
  · simp

lemma active (y : Charges Λ) : Active Λ (T₀.liftInt y) := by
  intro e he
  have hh (f) : e ∉ starEdges (T₀.pivot f) := fun h =>
    he (mem_biUnion.mpr ⟨_,T₀.in_box f,h⟩)
  simp only [liftInt,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply]
  constructor <;> apply sum_eq_zero <;> intro f hf <;>
    simp [((T₀.left f).1 e (hh f)).1,((T₀.left f).1 e (hh f)).2,
      ((T₀.right f).1 e (hh f)).1,((T₀.right f).1 e (hh f)).2]

end Template
end Melting.Hot

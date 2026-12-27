import Melting.RealBonds
import Melting.GammaMeasure

noncomputable section
open Orientation Finset Real
namespace Melting.Hot

variable {Λ : Region}

lemma spread_off (n : Modes Λ) (e) (he : e ∉ edges Λ) : spread n e = 0 := by simp [spread,he]
lemma spread_val (n : Modes Λ) (e : ↥(edges Λ)) : spread n e = n e := by simp [spread,e.property]

def cochain (Λ : Region) : Modes Λ →+ Field where
  toFun n := (fun e => -(spread n e).1,fun e => (spread n e).2)
  map_zero' := by
    apply Prod.ext <;> funext e <;> by_cases h : e ∈ edges Λ <;> simp [spread,h]
  map_add' n m := by
    have h (e) : spread (n+m) e = spread n e + spread m e := by
      by_cases hi : e ∈ edges Λ <;> simp [spread,hi]
    apply Prod.ext
    · funext e; simp only [h,Prod.fst_add,Pi.add_apply,neg_add]
    · funext e; simp only [h,Prod.snd_add,Pi.add_apply]

def pack (Λ : Region) (w : Field) : Modes Λ := fun e => (-w.1 e,w.2 e)
lemma unpack (w : Field) (h : Active Λ w) : cochain Λ (pack Λ w) = w := by
  apply Prod.ext <;> funext e <;> by_cases h' : e ∈ edges Λ
  all_goals simp [cochain,pack,spread,h'] <;> first | exact (h _ h').1.symm | exact (h _ h').2.symm

def qIndex (Λ : Region) := (qBox Λ).comp (cochain Λ)
abbrev Wind (Λ : Region) := ↥Λ → ℤ
def treeIndex (Λ : Region) : Modes Λ →+ Wind Λ where
  toFun n i := (n (treeEdge i)).2
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def embedInts (Λ : Region) : Discrete Λ →+ Modes Λ where
  toFun n i := (n.1 i,if h : i.val ∈ free Λ then n.2 ⟨_,h⟩ else 0)
  map_zero' := by ext <;> simp
  map_add' := by
    intros; funext i
    by_cases h : i.val ∈ free Λ <;> simp [h]

lemma tree_embed (n : Discrete Λ) : treeIndex Λ (embedInts Λ n) = 0 := by
  funext i; simp [treeIndex,treeEdge,embedInts,free,i.property]

def readInts (n : Modes Λ) : Discrete Λ :=
  (fun i => (n i).1,fun i => (n ⟨i.val,(mem_filter.mp i.property).1⟩).2)

lemma read_embed (n : Discrete Λ) : readInts (embedInts Λ n) = n := by
  apply Prod.ext <;> funext i <;> simp [readInts,embedInts,i.property]

lemma embed_read (n : Modes Λ) (h : treeIndex Λ n = 0) : embedInts Λ (readInts n) = n := by
  funext e
  apply Prod.ext
  · rfl
  · by_cases he : e.val ∈ free Λ
    · simp [embedInts,readInts,he]
    · have ht : (n e).2 = 0 := by
        obtain ⟨⟨i,j⟩,hi⟩ := e
        simp [free,hi] at he
        obtain ⟨rfl,hx⟩ := he
        exact congrFun h ⟨i,hx⟩
      simp [embedInts,he,ht]

def turnShift (Λ : Region) (n : Wind Λ) : Modes Λ := jump Λ (fun i => (0,n i))

lemma turn_tree (n : Wind Λ) (i : ↥Λ) :
    treeIndex Λ (turnShift Λ n) i = zeroExtend n (i.val+a) - zeroExtend n i := by
  have h (x : T) : (zeroExtend (fun i : ↥Λ => ((0 : T),n i)) x).2 = zeroExtend n x := by
    unfold zeroExtend; split <;> simp
  simp [treeIndex,turnShift,treeEdge,jump,h,head,tail]

lemma turn_onto (hΛ : IsBox Λ) (w : Wind Λ) : ∃ n : Wind Λ, treeIndex Λ (turnShift Λ n) = w := by
  obtain ⟨t,⟨ht,hs⟩,_⟩ := tree_section hΛ (fun e => -zeroExtend w e.1)
  let n := fun i : ↥Λ => t i.val
  have he (i : T) : zeroExtend n i = t i := by
    by_cases hi : i ∈ Λ <;> simp [zeroExtend,hi,n,ht]
  refine ⟨n,?_⟩
  funext i
  have h := hs i i.property
  rw [turn_tree,he,he]
  simp [zeroExtend,i.property] at h
  omega

def gaugeField (n : T → ℤ) : Field :=
  (fun e => -(n (tail e) • (head e - tail e)),fun e => n (head e) - n (tail e))

lemma turn_cochain (n : Wind Λ) : cochain Λ (turnShift Λ n) = gaugeField (zeroExtend n) := by
  have h (x : T) : zeroExtend (fun i : ↥Λ => ((0 : T),n i)) x = (0,zeroExtend n x) := by
    unfold zeroExtend; split <;> rfl
  apply Prod.ext <;> funext e <;> by_cases he : e ∈ edges Λ
  · simp [cochain,turnShift,spread,he,jump,h,gaugeField]
  · obtain ⟨ht,hh⟩ := not_or.mp (mt (edge_mem_iff Λ e).mpr he)
    simp [cochain,spread,he,gaugeField,zeroExtend,ht,hh]
  · simp [cochain,turnShift,spread,he,jump,h,gaugeField]
  · obtain ⟨ht,hh⟩ := not_or.mp (mt (edge_mem_iff Λ e).mpr he)
    simp [cochain,spread,he,gaugeField,zeroExtend,ht,hh]

lemma gauge_charge (n : T → ℤ) : qmap (gaugeField n) = 0 := by
  have h (e) : (gaugeField n).1 e - (gaugeField n).2 e • head e =
      n (tail e) • tail e - n (head e) • head e := by
    simp only [gaugeField,smul_sub,sub_smul]; abel
  funext f
  change qrow _ _ = _
  rw [qrow]
  simp_rw [h]
  obtain ⟨x,k⟩ := f
  cases k <;> simp [curl,gaugeField,head,tail,add_right_comm x a b] <;> abel

lemma turn_zero (n : Wind Λ) : qIndex Λ (turnShift Λ n) = 0 := by
  funext f; change qmap (cochain Λ (turnShift Λ n)) f = _
  rw [turn_cochain,gauge_charge]; rfl

variable {K : ℝ}
namespace Template
variable (L : Template Λ K)

def layer (q : Charges Λ) := pack Λ (L.liftInt q)
lemma layer_charge (q : Charges Λ) : qIndex Λ (L.layer q) = q := by
  change qBox Λ (cochain Λ (pack Λ _)) = q
  rw [unpack _ (L.active q),L.right_inv]

end Template

abbrev KernelInts (Λ : Region) := {n : Discrete Λ // qIndex Λ (embedInts Λ n) = 0}

namespace Template
variable (L : Template Λ K)

def combine (t : Wind Λ → Wind Λ) (z : KernelInts Λ × Charges Λ × Wind Λ) :=
  embedInts Λ z.1.val + turnShift Λ (t z.2.2) + L.layer z.2.1

lemma combine_q (t : Wind Λ → Wind Λ) (z : KernelInts Λ × Charges Λ × Wind Λ) :
    qIndex Λ (L.combine t z) = z.2.1 := by
  rw [combine,map_add,map_add,z.1.property,turn_zero,L.layer_charge,zero_add,zero_add]

theorem combine_bij {t : Wind Λ → Wind Λ} (ht : ∀ w, treeIndex Λ (turnShift Λ (t w)) = w) :
    Function.Bijective (L.combine t) := by
  constructor
  · rintro ⟨⟨u,hu⟩,q,w⟩ ⟨⟨v,hv⟩,r,s⟩ he
    have hh := congrArg (qIndex Λ) he
    rw [L.combine_q,L.combine_q] at hh
    change q = r at hh; subst r
    have he' : embedInts Λ u + turnShift Λ (t w) = embedInts Λ v + turnShift Λ (t s) :=
      add_right_cancel he
    have hw := congrArg (treeIndex Λ) he'
    rw [map_add,map_add,tree_embed,tree_embed,ht,ht,zero_add,zero_add] at hw
    subst s
    have huv := congrArg readInts (add_right_cancel he')
    rw [read_embed,read_embed] at huv
    subst v; rfl
  · intro z
    let q := qIndex Λ z
    let w := treeIndex Λ (z - L.layer q)
    let y := z - L.layer q - turnShift Λ (t w)
    have h₁ : treeIndex Λ y = 0 := by unfold y; rw [map_sub,ht]; exact sub_self _
    have h₂ : qIndex Λ (embedInts Λ (readInts y)) = 0 := by
      rw [embed_read y h₁]
      unfold y
      rw [map_sub,map_sub,L.layer_charge,turn_zero,sub_zero]; exact sub_self _
    refine ⟨(⟨readInts y,h₂⟩,q,w),?_⟩
    change embedInts Λ (readInts y) + turnShift Λ (t w) + L.layer q = _
    rw [embed_read y h₁]; unfold y; abel

end Template
end Melting.Hot

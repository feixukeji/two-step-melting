import Melting.CompareCost

noncomputable section
open Orientation Real Finset
namespace Melting.Hot

variable {Λ : Region} {K : ℝ}

def boundary (f : Face) : Finset Edge :=
  let x := f.1
  if f.2 then {(x,0),(x,2),(x,1)} else {(x+a,1),(x+b,0),(x,2)}

lemma boundary_card (f) : (boundary f).card ≤ 3 := by
  unfold boundary; split <;> apply le_trans (card_insert_le _ _) <;>
    apply Nat.add_le_add_right <;> exact card_le_two

lemma charge_local (f : ↥(faces Λ)) (z : Bonds Λ)
    (h : ∀ e : ↥(edges Λ), e.val ∈ boundary f.val → z e = 0) :
    realCharge Λ z f = 0 := by
  have he (e) (he : e ∈ boundary f.val) : realBonds Λ z e = 0 ∧ realTurns Λ z e = 0 := by
    by_cases hi : e ∈ edges Λ
    · simp [realBonds,realTurns,realExtend,hi,h ⟨e,hi⟩ he]
    · exact ⟨realBonds_out _ _ hi,realTurns_out _ _ hi⟩
  have hq : localQ (realBonds Λ z) (realTurns Λ z) f.val = 0 := by
    rcases f with ⟨⟨x,k⟩,hf⟩
    cases k
    · have h₁ := he (x+a,1) (by simp [boundary])
      have h₂ := he (x+b,0) (by simp [boundary])
      have h₃ := he (x,2) (by simp [boundary])
      simp [localQ,curl,h₁,h₂,h₃]
    · have h₁ := he (x,0) (by simp [boundary])
      have h₂ := he (x,1) (by simp [boundary])
      have h₃ := he (x,2) (by simp [boundary])
      simp [localQ,curl,h₁,h₂,h₃]
  change unGamma (localQ _ _ _) = _
  simp [hq,unGamma]

def eye (i : ↥(edges Λ)) (a : Offset) : Bonds Λ := Pi.single i a
def coeffRow (F : Bonds Λ →ₗ[ℝ] ℝ) (i : ↥(edges Λ)) : Offset :=
  ((F (eye i ((1,0),0)),F (eye i ((0,1),0))),F (eye i ((0,0),1)))

lemma dot_coeff (F : Bonds Λ →ₗ[ℝ] ℝ) (i : ↥(edges Λ)) (v : Offset) :
    dot3 (coeffRow F i) v = F (eye i v) := by
  have h : eye i v =
      v.1.1 • eye i ((1,0),0) + v.1.2 • eye i ((0,1),0) + v.2 • eye i ((0,0),1) := by
    funext e
    by_cases he : e = i
    · subst e; ext <;> simp [eye]
    · simp [eye,he]
  rw [h,map_add,map_add,map_smul,map_smul,map_smul]
  simp [dot3,coeffRow,mul_comm]

lemma row_rep (F : Bonds Λ →ₗ[ℝ] ℝ) (z : Bonds Λ) :
    (∑ i : ↥(edges Λ), dot3 (coeffRow F i) (z i)) = F z := by
  simp_rw [dot_coeff]
  rw [← map_sum]
  congr 1
  funext i
  simp [eye,Finset.sum_apply,Finset.sum_pi_single]

namespace Template
variable (L : Template Λ K)

def patch (x : T) : Finset Edge :=
  starEdges x ∪ (starEdges x).biUnion fun e => (L.near e).biUnion fun i => boundary i.val

lemma patch_size (x) : (L.patch x).card ≤ 222 := by
  have h (e) : ((L.near e).biUnion fun i => boundary i.val).card ≤ 36 := by
    apply card_biUnion_le.trans
    apply (sum_le_sum fun i _ => boundary_card i.val).trans
    simp; have := L.near_card e; omega
  apply (card_union_le _ _).trans
  have he := (card_biUnion_le (s := starEdges x) (t := fun e => (L.near e).biUnion
    fun i => boundary i.val)).trans (sum_le_sum fun i _ => h i)
  simp [star_size] at he
  rw [star_size]
  exact Nat.add_le_add_left he _

lemma angle_local (x) (z : Bonds Λ) (h : ∀ e : ↥(edges Λ), e.val ∈ L.patch x → z e = 0) :
    angleRow Λ x (L.proj z) = 0 := by
  have hp (e) (he : e ∈ starEdges x) : realExtend Λ (L.proj z) e = 0 := by
    by_cases hi : e ∈ edges Λ
    · let i : ↥(edges Λ) := ⟨e,hi⟩
      have hz := h i (mem_union_left _ he)
      have ht (f : ↥(faces Λ)) (hf : f ∈ L.near e) : realCharge Λ z f = 0 :=
        charge_local f z fun j hj => h _ (mem_union_right _ (mem_biUnion.mpr
          ⟨e,he,mem_biUnion.mpr ⟨f,hf,hj⟩⟩))
      have hL : L.liftReal (realCharge Λ z) i = 0 := by
        rw [L.lift_sum]
        exact sum_eq_zero fun f hf => by simp [summand,ht f hf]
      change (if h : e ∈ edges Λ then L.proj z ⟨e,h⟩ else 0) = 0
      rw [dite_eq_left hi]
      change z i - L.liftReal (realCharge Λ z) i = 0
      rw [hz,hL,sub_zero]
    · simp [realExtend,hi]
  change angle _ _ _ = _
  rw [angle,sum_eq_zero,zero_div]
  intro e he
  simp [endpoint,realBonds,realTurns,hp e he,dot]

def freqRow (x y : T) : Bonds Λ →ₗ[ℝ] ℝ :=
  (p/(2*π)) • ((angleRow Λ x - angleRow Λ y).comp L.proj)

def mark (x y : T) : Mark Λ where
  D := (L.patch x ∪ L.patch y) ∩ edges Λ
  sub := inter_subset_right
  F e := if h : e ∈ edges Λ then coeffRow (L.freqRow x y) ⟨e,h⟩ else 0
  support := by
    intro e he
    split
    next hi =>
      have hn : e ∉ L.patch x ∪ L.patch y := fun hu => he (mem_inter.mpr ⟨hu,hi⟩)
      have h (v : Offset) : L.freqRow x y (eye ⟨e,hi⟩ v) = 0 := by
        have hh (t) (ht : e ∉ L.patch t) : angleRow Λ t (L.proj (eye ⟨e,hi⟩ v)) = 0 :=
          L.angle_local t _ (fun i h => Pi.single_eq_of_ne
            (fun heq => ht (by simpa [heq] using h)) _)
        simp [freqRow,hh x (not_or.mp (mt mem_union.mpr hn)).1,
          hh y (not_or.mp (mt mem_union.mpr hn)).2]
      simp [coeffRow,h]
    · rfl

lemma mark_size (x y) : (L.mark x y).D.card ≤ 444 :=
  (card_le_card inter_subset_left).trans ((card_union_le _ _).trans
    (Nat.add_le_add (L.patch_size x) (L.patch_size y)))

lemma mark_eval (x y) (z : Ensemble Λ) :
    test (L.mark x y).F x y 0 (2*π) z =
    p * (angleRow Λ x (L.proj (Y Λ z)) - angleRow Λ y (L.proj (Y Λ z))) +
    2*π * (pointZ z.2 x - pointZ z.2 y) := by
  have he (i : ↥(edges Λ)) : (L.mark x y).F i = coeffRow (L.freqRow x y) i := by simp [mark,i.property]
  unfold test
  simp_rw [he,row_rep]
  simp [freqRow,insertion,dot]
  field_simp

end Template
end Melting.Hot

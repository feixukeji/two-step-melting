import Melting.Lower.Rows
import Melting.Lower.Split

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

open Orientation.Joint (fieldOf stressOf)

variable [d₀ : Regime] {Λ : Region} {B' : Finset Block} {k : ℕ} {β K L : ℝ}

def anchor : Slot Λ → Edge :=
  Sum.elim Subtype.val (Sum.elim (fun f => marker f.val) (fun f => marker f.val))

lemma Tests.zero (A : Tests (faces Λ) B' k) (i : Index k B') (e : Slot Λ)
    (h : anchor e ∉ A.D i) : stressRow Λ β K (A.w i) e = 0 := by
  have ho (f : Face) (hf : marker f ∉ A.D i) : included (-fieldOf (A.w i)) f = 0 := by
    by_cases hm : d₀.scalar = true
    · have hz : fieldOf (A.w i) f = 0 := by_contra fun he =>
        A.supp i _ hf (.inr ⟨hm,f.2,he⟩)
      simp [included,hm,hz]
    · simp [included,hm]
  rcases e with e|f|f
  · have hz : stressOf (A.w i) e = 0 := by_contra fun he => A.supp i _ h (.inl he)
    simp [stressRow,source,pack,hz]
  · simp [stressRow,source,pack,ho f h]
  · simp [stressRow,source,pack,ho f h]

theorem gram (A : Tests (faces Λ) B' k) (hb : 0 < β) (hL : 0 < L)
    (hβ : L ≤ β * unitScale^2) (hk : L ≤ K)
    {ι : Type} [Fintype ι] (z : ι → Config)
    (hx : ∀ j e, e ∉ edges Λ → B (z j).1 e = 0)
    (hs : ∀ j e, e ∉ edges Λ → (z j).2 e = 0) :
    Nonempty (Readings (fun j => rows Λ β K (z j)) (fun j => charge (z j))
      (labels B') (testsPer k B') (stressCost / L)) := by
  let C := stressCost/L
  have hc : 0 < C := div_pos stressCost_pos hL
  let f (i : Index k B') := probe (faces Λ) (reading (A.w i))
  let a (i : Index k B') := f i (labels B' i.1)
  have ha (i : Index k B') : 1 ≤ |a i| := A.own i
  have hn (i : Index k B') : a i ≠ 0 := abs_pos.mp (one_pos.trans_le (ha i))
  refine ⟨{
    v := fun i e => stressRow Λ β K (A.w i) e / (C * a i)
    orth := ?_
    bound := ?_
    coeff := fun i => (a i)⁻¹ • f i
    eval := ?_
    pick := ?_ }⟩
  · intro e i j hij
    by_cases h : anchor e ∈ A.D i
    · have he := disjoint_left.mp (A.disj (Set.mem_univ i) (Set.mem_univ j) hij) h
      rw [A.zero j e he,zero_div,mul_zero]
    · rw [A.zero i e h,zero_div,zero_mul]
  · intro i
    simp only [div_pow,← sum_div]
    change _ ≤ C⁻¹
    have hp := hn i
    rw [div_le_iff₀ (sq_pos_of_ne_zero (mul_ne_zero hc.ne' hp))]
    apply (A.cost hb hL hβ hk i).trans
    change C ≤ _
    have h₂ := pow_le_pow_left₀ zero_le_one (ha i) 2
    rw [sq_abs,one_pow] at h₂
    field_simp
    exact h₂
  · intro i j
    simp only [div_mul_eq_mul_div,← sum_div,test_eval hb (hL.trans_le hk) _ _ (hx j) (hs j),
      AddMonoidHom.smul_apply,smul_eq_mul,f,C]
    simp only [div_eq_mul_inv,mul_inv]; ring
  · intro i j
    simp only [AddMonoidHom.smul_apply,smul_eq_mul]
    by_cases h : j = i.1
    · subst j
      exact (inv_mul_cancel₀ (hn i)).trans (ite_eq_left rfl).symm
    · simp [h,f,A.other i j h]
end Melting.Lower

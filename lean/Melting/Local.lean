import Melting.Triangle
import Melting.Gauge
import Orientation.Korn

noncomputable section
open Orientation Real Function
namespace Melting
variable (X : Edge → V) (s : Edge → ℝ)

def starCost (x : T) := ∑ f ∈ starFaces x, faceCost X s f

lemma starCost_nonneg (x : T) : 0 ≤ starCost X s x :=
  Finset.sum_nonneg fun _ _ => faceCost_nonneg _ _ _

private lemma telescope {A B C D E F t : ℝ}
    (ha : |A-B| ≤ t) (hb : |C-B| ≤ t) (hc : |D-C| ≤ t)
    (hd : |D-E| ≤ t) (he : |E-F| ≤ t) :
    |A-A| ≤ 5*t ∧ |A-B| ≤ 5*t ∧ |A-C| ≤ 5*t ∧ |A-D| ≤ 5*t ∧
      |A-E| ≤ 5*t ∧ |A-F| ≤ 5*t := by
  simp only [abs_le] at *
  rcases ha with ⟨_,_⟩; rcases hb with ⟨_,_⟩; rcases hc with ⟨_,_⟩
  rcases hd with ⟨_,_⟩; rcases he with ⟨_,_⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

lemma star_chain (x : T) (e : Edge) (he : e ∈ starEdges x) :
    |endpoint X s (x,0) x - endpoint X s e x| ≤ 5 * √(18 * starCost X s x) := by
  have step {r : ℝ} {f : Face} (h : r^2 ≤ 18 * faceCost X s f) (hf : f ∈ starFaces x) :
      |r| ≤ √(18 * starCost X s x) := by
    apply le_sqrt_of_sq_le; rw [sq_abs]
    exact h.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := faceCost X s) (fun _ _ => faceCost_nonneg _ _ _) hf) (by norm_num))
  have h₀ := step (corner0 X s x) (by simp [starFaces])
  have h₁ := step (corner5 X s (x-a)) (by simp [starFaces])
  have h₂ := step (corner1 X s (x-a)) (by simp [starFaces])
  have h₃ := step (corner4 X s (x-a-b)) (by simp [starFaces])
  have h₄ := step (corner2 X s (x-b)) (by simp [starFaces])
  rw [sub_add_cancel,abs_sub_comm] at h₁
  rw [sub_add_cancel] at h₂
  simp only [sub_add_cancel,show x-a-b+a=x-b by abel] at h₃
  rw [sub_add_cancel] at h₄
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅⟩ := telescope h₀ h₁ h₂ h₃ h₄
  simp only [starEdges,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

lemma endpoint_bound (x : T) (e : Edge) (he : e ∈ starEdges x) :
    (endpoint X s e x - angle X s x)^2 ≤ 1800 * starCost X s x := by
  let t := √(18 * starCost X s x)
  let A := endpoint X s (x,0) x
  have h (i) (hi : i ∈ starEdges x) : |A - endpoint X s i x| ≤ 5*t :=
    star_chain X s _ _ hi
  have ha : |A - angle X s x| ≤ 5*t := by
    have hs := (Finset.abs_sum_le_sum_abs (fun i => A - endpoint X s i x) (starEdges x)).trans (Finset.sum_le_sum h)
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_const,star_size] at hs
    simp only [nsmul_eq_mul,Nat.cast_ofNat] at hs
    rw [abs_le] at hs ⊢
    unfold angle; constructor <;> linarith
  have ht : |endpoint X s e x - angle X s x| ≤ 10*t := by
    rw [abs_le] at ha ⊢
    have := abs_le.mp (h e he)
    constructor <;> linarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs,mul_pow,show t^2 = 18 * starCost X s x from
    Real.sq_sqrt (mul_nonneg (by norm_num) (starCost_nonneg _ _ _))] at hs
  linarith

lemma g_bound (e : Edge) :
    g X s e ^ 2 ≤ 3600 * (starCost X s (tail e) + starCost X s (head e)) := by
  have ht := endpoint_bound X s (tail e) e ((star_end _ _).mpr (.inl rfl))
  have hh := endpoint_bound X s (head e) e ((star_end _ _).mpr (.inr rfl))
  have hn : tail e ≠ head e := by
    obtain ⟨x,i⟩ := e
    fin_cases i <;> simp [head,tail,show a ≠ b by decide,
      show a ≠ 0 by decide,show b ≠ 0 by decide,Ne.symm (show a ≠ 0 by decide),
      Ne.symm (show b ≠ 0 by decide)]
  let U := endpoint X s e (tail e) - angle X s (tail e)
  let W := endpoint X s e (head e) - angle X s (head e)
  have hg : g X s e = U-W := by simp [g,U,W,endpoint,hn]; ring
  rw [hg]
  change U^2 ≤ _ at ht
  change W^2 ≤ _ at hh
  linarith only [ht,hh,sq_nonneg (U+W)]

end Melting

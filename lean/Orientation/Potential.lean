import Orientation.Geometry

/-! Discrete Poincaré lemma in lattice coordinates, including integer coefficients. -/
namespace Orientation

variable {M : Type} [AddCommGroup M]

private def primitive (f : ℤ → M) (c : M) (i : ℤ) : M :=
  Int.inductionOn' (motive := fun _ => M) i 0 c
    (fun k _ v => v + f k) (fun k _ v => v - f (k-1))

private lemma primitive_zero (f : ℤ → M) (c : M) : primitive f c 0 = c :=
  Int.inductionOn'_self

private lemma primitive_diff (f : ℤ → M) (c : M) (i : ℤ) :
    primitive f c (i+1) - primitive f c i = f i := by
  by_cases h : 0 ≤ i
  · unfold primitive
    rw [Int.inductionOn'_add_one h]
    abel
  · have hs : i+1 ≤ 0 := by omega
    have hi : primitive f c (i+1-1) = primitive f c (i+1) - f (i+1-1) :=
      Int.inductionOn'_sub_one hs
    rw [add_sub_cancel_right] at hi
    rw [hi]
    abel

omit [AddCommGroup M] in
lemma constant_int (f : ℤ → M) (h : ∀ i, f (i+1) = f i) (n : ℤ) : f n = f 0 := by
  induction n with
  | zero => rfl
  | succ i ih => exact (h _).trans ih
  | pred i ih => rw [← h,sub_add_cancel,ih]

theorem closed_potential (X : Edge → M) (hc : ∀ f, curl X f = 0) :
    ∃ v : T → M, v 0 = 0 ∧ ∀ e, X e = v (head e) - v (tail e) := by
  let base := primitive (fun i => X ((i,0),0)) 0
  let v := fun x : T => primitive (fun j => X ((x.1,j),1)) (base x.1) x.2
  have hv (i j : ℤ) : v (i,j+1) - v (i,j) = X ((i,j),1) := primitive_diff _ _ _
  have hh (i j : ℤ) : v (i+1,j) - v (i,j) = X ((i,j),0) := by
    let err := fun k => v (i+1,k) - v (i,k) - X ((i,k),0)
    have step (k : ℤ) : err (k+1) = err k := by
      have ht := hc ((i,k),true)
      have hb := hc ((i,k),false)
      simp [curl,a,b,sub_eq_zero] at ht hb
      have h₁ := hv i k
      have h₂ := hv (i+1) k
      unfold err
      rw [sub_eq_iff_eq_add.mp h₂, sub_eq_iff_eq_add.mp h₁, ← ht, sub_eq_iff_eq_add.mp hb]
      abel
    apply sub_eq_zero.mp
    change err j = 0
    rw [constant_int err step]
    simp only [err,v,primitive_zero,base,primitive_diff,sub_self]
  refine ⟨v, ?_, ?_⟩
  · simp [v,base,primitive_zero]
  · rintro ⟨⟨i,j⟩,k⟩
    fin_cases k
    · simpa [head,tail,a] using (hh i j).symm
    · simpa [head,tail,b] using (hv i j).symm
    · have ht := hc ((i,j),true)
      simp [curl,sub_eq_zero,← hh,← hv] at ht
      simp [head,tail,a,b]
      rw [← add_right_inj (v (i+1,j) - v (i,j)),ht]
      abel

end Orientation

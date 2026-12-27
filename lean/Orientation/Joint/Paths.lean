import Orientation.Joint.Branch

/-! Dual paths in lattice coordinates. It suffices to use a local upper
bound on all edge costs and pay a quadratic loss in the diameter. -/
noncomputable section
open Real
namespace Orientation.Joint

lemma reciprocal_zero : reciprocal 0 :=
  ⟨⟨0,by simp [dot]⟩,⟨0,by simp [dot]⟩⟩

lemma reciprocal_neg {x : V} (h : reciprocal x) : reciprocal (-x) := by
  obtain ⟨⟨m,h₁⟩,⟨n,h₂⟩⟩ := h
  refine ⟨⟨-m,?_⟩,⟨-n,?_⟩⟩ <;> simp [dot] at * <;> linarith

lemma reciprocal_add {x y : V} (h : reciprocal x) (g : reciprocal y) : reciprocal (x+y) := by
  obtain ⟨⟨m,h₁⟩,⟨n,h₂⟩⟩ := h
  obtain ⟨⟨a,g₁⟩,⟨b,g₂⟩⟩ := g
  refine ⟨⟨m+a,?_⟩,⟨n+b,?_⟩⟩ <;> simp [dot] at * <;> linarith

def Close (x y : V) (t : ℝ) : Prop :=
  ∃ R, reciprocal R ∧ √(sq (x-y-R)) ≤ t

lemma length_add (x y : V) : √(sq (x+y)) ≤ √(sq x) + √(sq y) := by
  have hd : dot x y ≤ √(sq x) * √(sq y) := by
    rw [← sqrt_mul (sq_nonneg' _)]
    exact le_sqrt_of_sq_le (sq_dot_le _ _)
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [add_sq,sq_sqrt (sq_nonneg' _),sq_sqrt (sq_nonneg' _)]
  simp [sq,dot] at hd ⊢
  linarith

variable {x y z : V} {r s : ℝ}

lemma Close.refl (x : V) : Close x x 0 := ⟨0,reciprocal_zero,by simp⟩

lemma Close.symm (h : Close x y r) : Close y x r := by
  obtain ⟨R,hR,hr⟩ := h
  refine ⟨-R,reciprocal_neg hR,?_⟩
  rw [show y-x- -R = -(x-y-R) by abel]
  rw [show ∀ v : V, sq (-v) = sq v from fun v => by simp [sq,dot]]
  exact hr

lemma Close.trans (h : Close x y r) (g : Close y z s) : Close x z (r+s) := by
  obtain ⟨R,hR,hr⟩ := h
  obtain ⟨S,hS,hs⟩ := g
  refine ⟨R+S,reciprocal_add hR hS,?_⟩
  rw [show x-z-(R+S) = (x-y-R)+(y-z-S) by abel]
  exact (length_add _ _).trans (add_le_add hr hs)

lemma Close.mono (h : Close x y r) (hrs : r ≤ s) : Close x y s :=
  h.imp fun _ hh => ⟨hh.1,hh.2.trans hrs⟩

def steps (o x : T) : ℕ := (x.1-o.1).natAbs + (x.2-o.2).natAbs

lemma steps_box (o x : T) : steps o x ≤ 2 * boxDist o x := by
  simp only [steps,boxDist,abs_eq_max_neg]
  omega

private lemma predecessor {o x : T} (h : x ≠ o) :
    ∃ y, steps o x = steps o y + 1 ∧
      (x = y+a ∨ x = y+b ∨ y = x+a ∨ y = x+b) := by
  by_cases ha : o.1 < x.1
  · exact ⟨x-a,by simp [steps,a]; omega,Or.inl (sub_add_cancel _ _).symm⟩
  by_cases hb : o.2 < x.2
  · exact ⟨x-b,by simp [steps,b]; omega,Or.inr (Or.inl (sub_add_cancel _ _).symm)⟩
  by_cases hc : x.1 < o.1
  · exact ⟨x+a,by simp [steps,a]; omega,Or.inr (Or.inr (Or.inl rfl))⟩
  have hd : x.2 < o.2 := by by_contra hn; exact h (Prod.ext (by omega) (by omega))
  exact ⟨x+b,by simp [steps,b]; omega,Or.inr (Or.inr (Or.inr rfl))⟩

private lemma dual_up (h : Face → V) (o : T) (N : ℕ) (M : ℝ)
    (he : ∀ e : Edge, steps o e.1 ≤ N →
      Close (h (leftFace e)) (h (rightFace e)) M) (x : T) (hx : steps o x ≤ N) :
    Close (h (x,true)) (h (o,true)) (2 * steps o x * M) := by
  have link (u v : T) (hu : steps o u ≤ N) (hv : steps o v ≤ N)
      (h' : u = v+a ∨ u = v+b) : Close (h (u,true)) (h (v,true)) (M+M) := by
    have hi : Close (h (u,true)) (h (v,false)) M := by
      rcases h' with rfl|rfl
      · simpa [leftFace,rightFace] using (he (v+a,1) hu).symm
      · simpa [leftFace,rightFace] using he (v+b,0) hu
    exact hi.trans (show Close (h (v,true)) (h (v,false)) M by
      simpa [leftFace,rightFace] using he (v,2) hv).symm
  by_cases h₀ : x = o
  · subst x; simpa [steps] using Close.refl (h (o,true))
  obtain ⟨y,hy,hxy⟩ := predecessor h₀
  have hy' : steps o y ≤ N := by omega
  have hl : Close (h (x,true)) (h (y,true)) (M+M) := by
    rcases hxy with h'|h'|h'
    · exact link x y hx hy' (Or.inl h')
    · exact link x y hx hy' (Or.inr h')
    · exact (link y x hy' hx h').symm
  apply (hl.trans (dual_up h o N M he y hy')).mono
  rw [hy]
  push_cast
  exact le_of_eq (by ring)
termination_by steps o x
decreasing_by omega

theorem dual_path (h : Face → V) (R : Edge → V) (hr : ∀ e, reciprocal (R e))
    (o f : Face) (D : ℕ) (hd : 1 ≤ D) (hf : boxDist o.1 f.1 ≤ D)
    (M : ℝ) (he : ∀ e : Edge, e.1 ∈ box o.1 D → sq (dual h e - R e) ≤ M) :
    Close (h f) (h o) (6 * D * √M) := by
  have H (e : Edge) (h' : steps o.1 e.1 ≤ 2*D) :
      Close (h (leftFace e)) (h (rightFace e)) (√M) := by
    have hb : e.1 ∈ box o.1 D := by
      simp [box]
      unfold steps at h'
      omega
    refine ⟨R e,hr e,?_⟩
    have eq : h (leftFace e) - h (rightFace e) = dual h e := by
      obtain ⟨x,j⟩ := e
      fin_cases j <;> simp [leftFace,rightFace,dual]
    rw [eq]
    exact sqrt_le_sqrt (he e hb)
  have hf' : steps o.1 f.1 ≤ 2*D := by have := steps_box o.1 f.1; omega
  have first (p : Face) (hp : steps o.1 p.1 ≤ 2*D) :
      Close (h p) (h (p.1,true)) (√M) := by
    obtain ⟨x,b⟩ := p
    cases b
    · simpa [leftFace,rightFace] using (H (x,2) hp).symm
    · exact (Close.refl _).mono (sqrt_nonneg _)
  have hu := dual_up h o.1 (2*D) (√M) H f.1 hf'
  apply (((first f hf').trans hu).trans (first o (by simp [steps])).symm).mono
  have h₁ : (steps o.1 f.1:ℝ) ≤ 2*D := by exact_mod_cast hf'
  have h₂ : (1:ℝ) ≤ D := by exact_mod_cast hd
  linarith only [mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg M),
    mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg M)]

end Orientation.Joint

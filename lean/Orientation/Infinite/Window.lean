import Orientation.Infinite.Fourier

/-! The window contains both types of faces. Bound the dual differences by
their wave estimates in the interior and by the uniform amplitude in the
one-layer margins on either side of the boundary. -/
noncomputable section
open MeasureTheory Real Filter Topology
namespace Orientation.Infinite

def window (n : ℕ) : Finset Face := D n ×ˢ Finset.univ
def windowE (n : ℕ) : Finset Edge := D n ×ˢ Finset.univ

lemma dual_eq (h : Face → V) (e : Edge) :
    dual h e = h (leftFace e) - h (rightFace e) := by
  obtain ⟨x,i⟩ := e
  fin_cases i <;> simp [dual,leftFace,rightFace]

lemma center_dist (e : Edge) : sq (center (leftFace e) - center (rightFace e)) ≤ 1 := by
  obtain ⟨x,i⟩ := e
  have hs := sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  fin_cases i <;> norm_num [leftFace,rightFace,center,sq,dot,a,b,lat,cart] <;>
    ring_nf <;> nlinarith

lemma window_inner {n : ℕ} {e : Edge} (h : e ∈ windowE n) :
    leftFace e ∈ window (n+1) ∧ rightFace e ∈ window (n+1) := by
  obtain ⟨x,i⟩ := e
  simp [windowE,D,box] at h
  fin_cases i <;> simp [leftFace,rightFace,window,D,box,a,b] <;> omega

lemma window_outer {n : ℕ} {e : Edge}
    (h : leftFace e ∈ window n ∨ rightFace e ∈ window n) : e ∈ windowE (n+1) := by
  obtain ⟨x,i⟩ := e
  simp [windowE,D,box]
  fin_cases i <;> simp [leftFace,rightFace,window,D,box,a,b] at h <;> omega

lemma card_win (n : ℕ) : ((windowE n).card : ℝ) = 3*vol n := by
  simp [windowE,vol,mul_comm]

lemma window_sub (n : ℕ) : windowE n ⊆ windowE (n+2) := by
  intro e he
  simp [windowE,D,box] at he ⊢
  omega

lemma diff_bound {x y : V} {M : ℝ} (hx : sq x ≤ M) (hy : sq y ≤ M) :
    sq (x-y) ≤ 4*M := by
  simp only [sq,dot,Prod.fst_sub,Prod.snd_sub] at *
  linarith [sq_nonneg (x.1+y.1),sq_nonneg (x.2+y.2)]

lemma dual_window (n : ℕ) (h : Face → V) {M L : ℝ}
    (hb : ∀ f, sq (h f) ≤ M)
    (hl : ∀ e, sq (h (leftFace e)-h (rightFace e)) ≤ L) :
    dualSq (window (n+1)) h ≤ 3*vol n*L + 12*(vol (n+2)-vol n)*M := by
  let g := (window (n+1) : Set Face).indicator h
  let F := fun e => sq (dual g e)
  have hM := (sq_nonneg' _).trans (hb (0,true))
  have hg (f) : sq (g f) ≤ M := by
    by_cases hf : f ∈ window (n+1)
    · simpa [g,hf] using hb f
    simp [g,hf,hM]
  have hs : Function.support F ⊆ (windowE (n+2) : Set Edge) := by
    intro e he
    by_contra hn
    have hh := mt (@window_outer (n+1) e) hn
    rw [not_or] at hh
    exact he (by simp [F,dual_eq,g,hh])
  change ∑ᶠ e, F e ≤ _
  rw [finsum_eq_sum_of_support_subset _ hs,← Finset.sum_sdiff (window_sub n)]
  have hi : (∑ e ∈ windowE n, F e) ≤ 3*vol n*L := by
    rw [← card_win,← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro e he
    simpa [F,dual_eq,g,(window_inner he).1,(window_inner he).2] using hl e
  have ho : (∑ e ∈ windowE (n+2) \ windowE n, F e) ≤ 12*(vol (n+2)-vol n)*M := by
    refine (Finset.sum_le_sum (g := fun _ => 4*M) (fun e _ => ?_)).trans ?_
    rotate_left
    · rw [Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset (window_sub n),
        Nat.cast_sub (Finset.card_le_card (window_sub n)),card_win,card_win]
      exact le_of_eq (by ring)
    · unfold F
      rw [dual_eq]
      exact diff_bound (hg _) (hg _)
  linarith

lemma crude_window (n : ℕ) (h : Face → V) (hb : ∀ f, sq (h f) ≤ 1) :
    dualSq (window (n+1)) h ≤ 300*vol (n+1) := by
  have hu : vol (n+2) ≤ 25 * vol (n+1) := by
    simp only [vol,D,box_card]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact (dual_window n h hb (fun e => diff_bound (hb _) (hb _))).trans (by linarith)

def polSq (ξ : Pol) := ∑ i, ‖ξ i‖^2
lemma pol_nn (ξ : Pol) : 0 ≤ polSq ξ := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma pol_window (n : ℕ) (k : V) (ξ : Pol) (p : ℂ → ℝ)
    (hp : ∀ x y, |p x - p y| ≤ ‖x-y‖) (hp₀ : p 0 = 0) :
    dualSq (window (n+1)) (polField k ξ p) ≤
      3*vol n*(sq k * polSq ξ) + 12*(vol (n+2)-vol n)*polSq ξ := by
  apply dual_window
  · intro f
    have hi (i : Axis) : p (star (ξ i)*wave k f) ^ 2 ≤ ‖ξ i‖^2 := by
      have hi := hp (star (ξ i)*wave k f) 0
      simp only [hp₀,sub_zero,norm_mul,norm_star,wave,norm_phase,mul_one] at hi
      simpa [wave] using pow_le_pow_left₀ (abs_nonneg _) hi 2
    simp only [sq,polField,dot,polSq,Fin.sum_univ_two]
    linarith [hi 0,hi 1]
  · intro e
    exact (pol_lipschitz k ξ p hp _ _).trans (mul_le_of_le_one_right
      (mul_nonneg (sq_nonneg' _) (pol_nn ξ)) (center_dist e))

def symbol (ε : ℝ) (k : V) (n : ℕ) :=
  ε*(6*vol n*sq k + 24*(vol (n+2)-vol n))/vol (n+1)

lemma symbol_limit (ε : ℝ) (k : V) :
    Tendsto (symbol ε k) atTop (𝓝 (6*ε*sq k)) := by
  have h := (vol_ratio 1).add_const 1
  simp only [zero_add] at h
  have h' := ((tendsto_const_nhds (x := ε)).mul
    ((tendsto_const_nhds (x := 6*sq k)).add ((vol_ratio 2).const_mul 24))).div h one_ne_zero
  simp only [mul_zero,add_zero,div_one] at h'
  rw [show 6*ε*sq k = ε*(6*sq k) by ring]
  refine h'.congr fun n => ?_
  have hv := (vol_pos n).ne'
  have hv' := (vol_pos (n+1)).ne'
  dsimp only [symbol,Pi.div_apply]
  rw [show (vol (n+1)-vol n)/vol n+1 = vol (n+1)/vol n by field_simp; ring]
  field_simp

end Orientation.Infinite

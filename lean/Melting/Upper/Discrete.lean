import Melting.Upper.Envelope

/-! Uniformity for the full triangular lattice discrete Gaussian, for 1 ≤ κ ≤ K.
The integer used to translate the law is obtained by rounding the Gaussian center
down in the lattice basis. -/
noncomputable section
open Orientation Real
namespace Melting.Upper

def logWeight (κ : ℝ) (h : V) (i : T) := dot h (vec i) - κ * Orientation.sq (lat i)
def weight (κ : ℝ) (h : V) (i : T) := exp (logWeight κ h i)
def normalizer (κ : ℝ) (h : V) := ∑' i, weight κ h i
def law (κ : ℝ) (h : V) (i : T) := weight κ h i / normalizer κ h

def offset (κ : ℝ) (h : V) : T :=
  (⌊(2*h.1-h.2)/(3*κ)⌋,⌊(2*h.2-h.1)/(3*κ)⌋)
def residual (κ : ℝ) (h : V) (z : T) : V :=
  (h.1-κ*(2*z.1+z.2),h.2-κ*(z.1+2*z.2))
def tailConst (K : ℝ) := 2*(3*K+10)^2
def atomConst (K : ℝ) := exp (-K) / massBound (tailConst K)

lemma lat_sq (i : T) : Orientation.sq (lat i) =
    (i.1:ℝ)^2 + i.1*i.2 + (i.2:ℝ)^2 := by
  simp only [Orientation.sq,dot,lat,cart]
  linear_combination ((i.2:ℝ)^2/4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

lemma logWeight_add (κ : ℝ) (h : V) (z i : T) :
    logWeight κ h (i+z) = logWeight κ h z + logWeight κ (residual κ h z) i := by
  simp [logWeight,lat_sq,residual,dot,vec,-lat_add]
  ring

variable {κ K : ℝ} {h : V}

lemma residual_bounds (hk : 1 ≤ κ) (hu : κ ≤ K) (h : V) :
    let r := residual κ h (offset κ h)
    (0 ≤ r.1 ∧ r.1 ≤ 3*K) ∧ (0 ≤ r.2 ∧ r.2 ≤ 3*K) := by
  have hp : 0 < 3*κ := by linarith
  have hb (x : ℝ) := And.intro ((le_div_iff₀ hp).mp (Int.floor_le (x/(3*κ))))
    ((div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x/(3*κ))))
  have hx := hb (2*h.1-h.2)
  have hy := hb (2*h.2-h.1)
  simp only [residual,offset]
  constructor <;> constructor <;> linarith

lemma logWeight_bound (hk : 1 ≤ κ) (hu : κ ≤ K) (h : V) (i : T) :
    logWeight κ (residual κ h (offset κ h)) i ≤ tailConst K - 10*taxicab i := by
  obtain ⟨hx,hy⟩ := residual_bounds hk hu h
  have hc (x y : ℝ) (hb : 0 ≤ x ∧ x ≤ 3*K) :
      x*y + 10*|y| ≤ (3*K+10)^2 + y^2/2 := by
    have hs := sq_nonneg (3*K+10-|y|)
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self y) hb.1,
      mul_le_mul_of_nonneg_right hb.2 (abs_nonneg y),sq_abs y]
  rw [logWeight,lat_sq,taxicab,Int.norm_eq_abs,Int.norm_eq_abs,tailConst]
  unfold dot vec
  linarith only [hc _ i.1 hx,hc _ i.2 hy,
    mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg ((i.1:ℝ)+i.2)),
    mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg (i.1:ℝ)),
    mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg (i.2:ℝ)),
    sq_nonneg ((i.1:ℝ)+i.2)]

lemma weight_bound (hk : 1 ≤ κ) (hu : κ ≤ K) (h : V) (i : T) :
    weight κ h (i+offset κ h) ≤ weight κ h (offset κ h) * exp (tailConst K - 10*taxicab i) := by
  rw [weight,weight,logWeight_add,← exp_add,exp_le_exp]
  exact add_le_add_right (logWeight_bound hk hu h i) _

lemma normalizer_bounds (hk : 1 ≤ κ) (hu : κ ≤ K) (h : V) :
    HasSum (weight κ h) (normalizer κ h) ∧
    weight κ h (offset κ h) ≤ normalizer κ h ∧
    normalizer κ h ≤ weight κ h (offset κ h) * massBound (tailConst K) := by
  let z := offset κ h
  have hs := (massBound_sum (tailConst K)).mul_left (weight κ h z)
  have hb (i : T) : weight κ h (i+z) ≤ weight κ h z * exp (tailConst K - taxicab i) := by
    apply (weight_bound hk hu h i).trans
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [taxi_pos i])) (exp_nonneg _)
  have hf : Summable (weight κ h ∘ Equiv.addRight z) :=
    Summable.of_nonneg_of_le (fun _ => exp_nonneg _) hb hs.summable
  have ht := (Equiv.addRight z).summable_iff.mp hf
  exact ⟨ht.hasSum,ht.le_tsum z (fun _ _ => exp_nonneg _),
    hasSum_le hb ((Equiv.addRight z).hasSum_iff.mpr ht.hasSum) hs⟩

lemma normalizer_pos (hk : 1 ≤ κ) (h : V) : 0 < normalizer κ h :=
  (exp_pos _).trans_le (normalizer_bounds hk le_rfl h).2.1

lemma law_envelope (hk : 1 ≤ κ) (hu : κ ≤ K) (h : V) :
    Envelope (law κ h) (offset κ h) (atomConst K) (tailConst K) := by
  let z := offset κ h
  let r := residual κ h z
  have hp := normalizer_pos hk h
  have hm := massBound_pos (tailConst K)
  obtain ⟨hs,hl,hr⟩ := normalizer_bounds hk hu h
  refine ⟨div_pos (exp_pos _) hm,fun i => div_nonneg (exp_nonneg _) hp.le,?_,?_,?_⟩
  · have hd := hs.div_const (normalizer κ h)
    rw [div_self hp.ne'] at hd
    exact hd
  · intro i
    rw [law,div_le_iff₀ hp,mul_comm]
    exact (weight_bound hk hu h i).trans (mul_le_mul_of_nonneg_right hl (exp_nonneg _))
  · obtain ⟨hx,hy⟩ := residual_bounds hk hu h
    have hb (i : T) (hi : -K ≤ logWeight κ r i) : atomConst K ≤ law κ h (i+z) := by
      rw [atomConst,law,div_le_div_iff₀ hm hp,weight,logWeight_add,exp_add]
      apply (mul_le_mul_of_nonneg_left hr (exp_nonneg _)).trans
      rw [mul_left_comm,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr hi) (exp_nonneg _)) hm.le
    have h₀ := hb 0 (by simp [logWeight,vec,dot]; linarith)
    rw [zero_add] at h₀
    refine ⟨h₀,hb a ?_,hb b ?_⟩
    · simp [logWeight,lat_sq,vec,dot,a]
      change κ ≤ (residual κ h (offset κ h)).1 + K
      linarith
    · simp [logWeight,lat_sq,vec,dot,b]
      change κ ≤ (residual κ h (offset κ h)).2 + K
      linarith

def mean (κ : ℝ) (h : V) := bary (law κ h)
def W (κ : ℝ) := conv (law κ 0)
def amp (κ : ℝ) (h : V) := prefactor (law κ h) (mean κ h)

theorem law_centered (hk : 1 ≤ κ) (hu : κ ≤ K) (h : V) :
    Centered (law κ h) (disp (mean κ h)) (atomConst K) (momentBound (tailConst K)) :=
  (law_envelope hk hu h).centered

theorem gaussian_local_limit (hk : 1 ≤ κ) (hu : κ ≤ K) (h : V)
    {n : ℕ} (hn : 0 < n) (i : T) :
    |(n:ℝ) * conv (law κ h) n i - amp κ h| ≤
      realError (atomConst K) (momentBound (tailConst K)) / n *
      (1+‖(n:ℝ) • mean κ h - vec i‖^2) :=
  (law_centered hk hu h).real_local_limit hn i

end Melting.Upper

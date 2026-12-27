import Melting.Upper.RealSlice

/-! A chart on a fixed ball in the mean variable, uniform over the whole
real plane. This is a ball of radius proportional to n for the sum. -/
noncomputable section
open Orientation Real
namespace Melting.Upper

def chartCost (K : ℝ) :=
  |ampCost (atomConst K) (tailConst K)| * (16/atomConst K+1) / ampMin K
def tiltCost (K : ℝ) := 16 / atomConst K

lemma atom_pos (K : ℝ) : 0 < atomConst K := div_pos (exp_pos _) (massBound_pos _)
lemma tilt_pos (K : ℝ) : 0 < tiltCost K := div_pos (by norm_num) (atom_pos _)
lemma chartCost_nonneg (K : ℝ) : 0 ≤ chartCost K := by
  have h := atom_pos K
  have hm := ampMin_pos K
  unfold chartCost; positivity

def chartRadius (K : ℝ) :=
  let m := atomConst K
  let D := tailConst K
  min (targetRadius m D) (min (rate m / 2 / (varCost D*(tiltCost K+1)))
    (1/2 / (chartCost K+1)))

lemma chart_pos (K : ℝ) : 0 < chartRadius K := by
  have ht := tilt_pos K
  have hc := chartCost_nonneg K
  have hv := varCost_pos (tailConst K)
  have hm := rate_pos (atom_pos K)
  exact lt_min (target_pos (atom_pos _) _) (lt_min (by positivity) (by positivity))

/-- d is measured from the real base mean, in units of one summand. -/
structure Chart (κ K : ℝ) (g : V) where
  h : CV → CV
  l : CV → ℂ
  a : CV → ℂ
  centered : h 0 = liftR g
  cumulant : ∀ d, l d = localEll κ g (h d)
  bound : ∀ d, ‖d‖ ≤ chartRadius K → ‖h d-liftR g‖ ≤ tiltCost K*‖d‖
  amplitude : ∀ d, ‖d‖ ≤ chartRadius K →
    ‖a d / (amp κ g:ℂ) - 1‖ ≤ chartCost K*‖d‖
  saddle : ∀ d, ‖d‖ ≤ chartRadius K →
    HasSum (fun i => mgfTerm (law κ g) (h d-liftR g) i •
      (liftR (disp (mean κ g) i) - d)) 0
  real : ∀ x : V, ‖x‖ ≤ chartRadius K → ∃ v : V,
    h (liftR x) = liftR v ∧ mean κ v = mean κ g + x ∧
    l (liftR x) = (ell κ v:ℂ) ∧ a (liftR x) = (amp κ v:ℂ)
  holo : ∀ (s : Set ℂ), IsOpen s → ∀ f : ℂ → CV, DifferentiableOn ℂ f s →
    (∀ t ∈ s, ‖f t‖ ≤ chartRadius K) →
    DifferentiableOn ℂ (h ∘ f) s ∧ DifferentiableOn ℂ (l ∘ f) s ∧ DifferentiableOn ℂ (a ∘ f) s

variable {κ K : ℝ} {g : V} {d : CV}

lemma chart_small (hd : ‖d‖ ≤ chartRadius K) : chartCost K * ‖d‖ ≤ 1/2 := by
  have h := chartCost_nonneg K
  have ht : ‖d‖ ≤ 1/2/(chartCost K+1) := hd.trans
    ((min_le_right _ _).trans (min_le_right _ _))
  linarith only [(le_div_iff₀ (by positivity)).mp ht,norm_nonneg d]

lemma newton_mass {m D : ℝ} (hm' : m ≤ 1) {u : CV}
    (hu : ‖u‖ ≤ newtonRadius m D) : momentBound D * ‖u‖^2 ≤ 1/2 := by
  have hM : 0 < momentBound D := massBound_pos _
  have ht : ‖u‖ ≤ m/(16*momentBound D) := hu.trans (min_le_right _ _)
  have h1 : ‖u‖ ≤ 1 := hu.trans (min_le_left _ _)
  linarith only [hm', (le_div_iff₀ (by positivity)).mp ht,
    mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg u) h1 (by decide : (2:ℕ) ≠ 0)) hM.le]

lemma Envelope.atom_le_one {p : T → ℝ} {z : T} {m D : ℝ} (H : Envelope p z m D) : m ≤ 1 := by
  have h := H.total.summable.le_tsum z (fun i _ => H.nonneg i)
  rw [H.total.tsum_eq] at h
  exact H.atoms.1.trans h

theorem chart_exists (hk : 1 ≤ κ) (hu : κ ≤ K) (g : V) : Nonempty (Chart κ K g) := by
  let H := law_envelope hk hu g
  let w := H.solve
  let h := fun d => liftR g + w d
  have ht (d : CV) (hd : ‖d‖ ≤ chartRadius K) :
      ‖d‖ ≤ targetRadius (atomConst K) (tailConst K) := hd.trans (min_le_left _ _)
  have hb (d : CV) (hd : ‖d‖ ≤ chartRadius K) : ‖w d‖ ≤ tiltCost K * ‖d‖ :=
    H.solve_bound (ht d hd)
  have good (d : CV) (hd : ‖d‖ ≤ chartRadius K) : Good (atomConst K) (tailConst K) d (w d) := by
    have hn := (H.solution (ht d hd)).1
    refine ⟨(ht d hd).trans (min_le_left _ _),hn.trans (min_le_left _ _),
      newton_mass H.atom_le_one hn,?_⟩
    have hv := varCost_pos (tailConst K)
    have hp := tilt_pos K
    have hs : ‖d‖ ≤ rate (atomConst K)/2 / (varCost (tailConst K)*(tiltCost K+1)) :=
      hd.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [(le_div_iff₀ (by positivity)).mp hs,
      mul_le_mul_of_nonneg_left (hb d hd) hv.le]
  have hs (d : CV) : h d - liftR g = w d := add_sub_cancel_left _ _
  refine ⟨⟨h,localEll κ g ∘ h,fun d => ampC (law κ g) d (w d),?_,fun _ => rfl,?_,?_,?_,?_,?_⟩⟩
  · have he := hb 0 (by simpa using (chart_pos K).le)
    rw [norm_zero,mul_zero,norm_le_zero_iff] at he
    simp [h,he]
  · intro d hd
    rw [hs]; exact hb d hd
  · intro d hd
    have hp := (ampMin_pos _).trans_le (amp_lower hk hu g)
    have he := H.amp_close (good d hd)
    change ‖_ - (amp κ g:ℂ)‖ ≤ _ at he
    rw [div_sub_one (by exact_mod_cast hp.ne'),norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp]
    apply (div_le_div_of_nonneg_right he hp.le).trans
    unfold chartCost
    rw [div_mul_eq_mul_div]
    have hpos := atom_pos K
    apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (ampMin_pos _) (amp_lower hk hu g))
    apply div_le_div_of_nonneg_right _ hp.le
    rw [mul_assoc]
    apply mul_le_mul (le_abs_self _) _ (by positivity) (abs_nonneg _)
    change ‖w d‖ + ‖d‖ ≤ (tiltCost K+1)*‖d‖
    linarith [hb d hd]
  · intro d hd
    rw [hs]
    exact H.saddle (ht d hd)
  · intro x hx
    have hd := ht (liftR x) (by simpa)
    obtain ⟨v,hv⟩ := H.solve_real x hd
    have he := H.saddle hd
    rw [hv] at he
    have hm := saddle_mean hk g v x he
    refine ⟨g+v,?_,hm,?_,?_⟩
    · simp [h,w,hv]
    · simpa [h,w,hv] using localEll_real hk g (g+v)
    · unfold w
      rw [hv]
      exact ampC_real hk g v x hm
  · intro s ho f hf hd
    have hw := H.solve_holo ho hf (fun t h => ht _ (hd t h))
    have hh : DifferentiableOn ℂ (h ∘ f) s := (differentiableOn_const (liftR g)).add hw
    refine ⟨hh,localEll_holo hk hu g ho hh ?_ ?_,
      H.amp_holo ho hf hw (fun t h => good _ (hd t h))⟩
    · intro t h'
      rw [hs]
      exact (good _ (hd t h')).tilt
    · intro t h'
      rw [hs]
      exact (good _ (hd t h')).mass

end Melting.Upper

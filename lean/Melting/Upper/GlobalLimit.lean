import Melting.Upper.Agreement

/-! A single analytic choice on the entire tube, with a bound independent
of the real part. The mean variable is q/n. -/
noncomputable section
open Orientation Real Filter Metric
open scoped Topology
namespace Melting.Upper

variable {κ K : ℝ} (hk : 1 ≤ κ) (hu : κ ≤ K)

def inverseMean (hk : 1 ≤ κ) (v : V) := (mean_onto hk v).choose
lemma inverse_mean (hk : 1 ≤ κ) (v : V) : mean κ (inverseMean hk v) = v :=
  (mean_onto hk v).choose_spec
def globalChart (hk : 1 ≤ κ) (hu : κ ≤ K) (q : CV) :=
  (chart_exists hk hu (inverseMean hk (realPart q))).some.value q

lemma proj_norm (q : CV) : ‖q - proj q‖ = ‖imaginary q‖ := by
  have eq : q - proj q = Complex.I • liftR (imaginary q) := by
    have h := line_I q
    unfold line at h
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact h.symm)
  rw [eq,norm_smul,Complex.norm_I,one_mul,norm_liftR]

lemma globalChart_eq {q : CV} {g : V} (c : Chart κ K g)
    (hq : ‖q - liftR (mean κ g)‖ ≤ chartRadius K / 3) :
    globalChart hk hu q = c.value q := by
  apply agreement hk _ _ _ hq
  rw [inverse_mean]
  exact (proj_norm q).le.trans ((imaginary_le q _).trans hq)

lemma globalChart_real (x : V) :
    let g := inverseMean hk x
    globalChart hk hu (liftR x) = (liftR g,(ell κ g:ℂ),(amp κ g:ℂ)) := by
  let g := inverseMean hk x
  obtain ⟨c⟩ := chart_exists hk hu g
  have h : ‖liftR x - liftR (mean κ g)‖ = 0 := by simp [g,inverse_mean]
  have hp := chart_pos K
  rw [globalChart_eq hk hu c (by rw [h]; positivity)]
  obtain ⟨v,hv,he⟩ := c.value_real (by rw [h]; exact hp.le)
  rw [he,mean_injective hk (hv.trans (inverse_mean hk x).symm)]

theorem globalChart_holo {s : Set ℂ} (hs : IsOpen s) {f : ℂ → CV}
    (hf : DifferentiableOn ℂ f s) (hi : ∀ t ∈ s, ‖imaginary (f t)‖ < chartRadius K / 3) :
    DifferentiableOn ℂ (globalChart hk hu ∘ f) s := by
  intro t ht
  let g := inverseMean hk (realPart (f t))
  obtain ⟨c⟩ := chart_exists hk hu g
  let U := {w | w ∈ s ∧ ‖f w-liftR (mean κ g)‖ < chartRadius K/3}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    exact Filter.inter_mem (hs.mem_nhds hw.1)
      (((hf.continuousOn.continuousAt (hs.mem_nhds hw.1)).sub continuousAt_const).norm
        (gt_mem_nhds hw.2))
  have ht' : t ∈ U := by
    refine ⟨ht,?_⟩
    unfold g
    rw [inverse_mean]
    exact (proj_norm _).trans_lt (hi t ht)
  have hd := c.value_holo ho (hf.mono (show U ⊆ s from fun _ h => h.1))
    fun w hw => le_trans hw.2.le (by linarith [chart_pos K])
  have eq : globalChart hk hu ∘ f =ᶠ[𝓝 t] (fun w => c.value (f w)) := by
    filter_upwards [ho.mem_nhds ht'] with w hw
    exact globalChart_eq hk hu c hw.2.le
  exact ((hd.differentiableAt (ho.mem_nhds ht')).congr_of_eventuallyEq eq).differentiableWithinAt

def average (n : ℕ) (q : CV) : CV := (n:ℝ)⁻¹ • q
def globalError (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (b : T) (q : CV) :=
  let x := globalChart hk hu (average n q)
  (n:ℂ) * W κ n b * Complex.exp (pair x.1 (vec b) - n * x.2.1) / x.2.2 - 1

lemma average_delta {n : ℕ} (hn : 0 < n) (g : V) (q : CV) :
    average n q - liftR (mean κ g) = delta κ g n q := by
  have he : liftR ((n:ℝ) • mean κ g) = (n:ℝ) • liftR (mean κ g) := by
    ext <;> simp [liftR]
  rw [delta,he,smul_sub,inv_smul_smul₀ (by positivity),average]

lemma avg_imag {n : ℕ} (q : CV) :
    ‖imaginary (average n q)‖ = ‖imaginary q‖ / n := by
  have he : imaginary (average n q) = (n:ℝ)⁻¹ • imaginary q := by
    ext <;> simp [imaginary,average,Complex.real_smul]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_eq_inv_mul]

lemma global_amp_ne {q : CV} (h : ‖imaginary q‖ < chartRadius K / 3) :
    (globalChart hk hu q).2.2 ≠ 0 := by
  let g := inverseMean hk (realPart q)
  obtain ⟨c⟩ := chart_exists hk hu g
  have hq : ‖q-liftR (mean κ g)‖ ≤ chartRadius K/3 := by
    unfold g
    rw [inverse_mean]
    exact (proj_norm _).le.trans h.le
  rw [globalChart_eq hk hu c hq]
  exact c.amp_ne (hq.trans (by linarith [chart_pos K]))

theorem global_error_holo {s : Set ℂ} (hs : IsOpen s) {f : ℂ → CV}
    (hf : DifferentiableOn ℂ f s) {n : ℕ}
    (hi : ∀ t ∈ s, ‖imaginary (f t)‖ / n < chartRadius K / 3) (b : T) :
    DifferentiableOn ℂ (fun t => globalError hk hu n b (f t)) s := by
  have ha : DifferentiableOn ℂ (fun t => average n (f t)) s := by unfold average; fun_prop
  have h (t : ℂ) (ht : t ∈ s) : ‖imaginary (average n (f t))‖ < chartRadius K / 3 := by
    rw [avg_imag]; exact hi t ht
  have hd := globalChart_holo hk hu hs ha h
  have hp : DifferentiableOn ℂ (fun t => pair (globalChart hk hu (average n (f t))).1 (vec b)) s := by
    simp only [Function.comp_def] at hd
    unfold pair
    fun_prop
  exact ((DifferentiableOn.mul (differentiableOn_const _)
    (hp.sub (DifferentiableOn.mul (differentiableOn_const _) hd.snd.fst)).cexp).div hd.snd.snd
      (fun t ht => global_amp_ne hk hu (h t ht))).sub (differentiableOn_const _)

omit hk hu in
/-- (12), on the entire complex tube. All points use the same function.
The radius B is arbitrary, and one may take B=10. -/
theorem tilted_local_limit (K B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ κ : ℝ, ∀ (hk : 1 ≤ κ) (hu : κ ≤ K),
    (∀ b : T, ∀ q : CV, ‖imaginary q‖ ≤ B →
      ‖globalError hk hu n b q‖ ≤ C / n * (1+‖vec b - realPart q‖^2)) ∧
    (∀ (s : Set ℂ), IsOpen s → ∀ f : ℂ → CV, DifferentiableOn ℂ f s →
      (∀ t ∈ s, ‖imaginary (f t)‖ ≤ B) →
      ∀ b, DifferentiableOn ℂ (fun t => globalError hk hu n b (f t)) s) := by
  obtain ⟨C,hC,N,h⟩ := uniform_local_limit K B hB
  refine ⟨C,hC,?_⟩
  apply eventually_atTop.1
  have hs := (tendsto_const_div_atTop_nhds_zero_nat B).eventually_lt_const
    (show 0 < chartRadius K / 3 by have := chart_pos K; positivity)
  filter_upwards [eventually_ge_atTop N,hs,eventually_gt_atTop (0:ℕ)] with n hn h1 hn' κ hk hu
  have hi (x : ℝ) (hx : x ≤ B) : x/n < chartRadius K / 3 :=
    (div_le_div_of_nonneg_right hx (Nat.cast_nonneg _)).trans_lt h1
  refine ⟨?_,fun s hs f hf h b => global_error_holo hk hu hs hf
    (fun t ht => hi _ (h t ht)) b⟩
  intro b q hq
  obtain ⟨g,c,he,_,hb,_⟩ := h n hn κ hk hu (realPart q)
  have hproj : ‖q - liftR (realPart q)‖ ≤ B := (proj_norm q).le.trans hq
  have hh : ‖average n q - liftR (mean κ g)‖ ≤ chartRadius K/3 := by
    rw [average_delta hn',delta_norm,he]
    exact (hi _ hproj).le
  have ht := hb b q hproj
  unfold globalError
  rw [globalChart_eq hk hu c hh]
  simpa only [Chart.value,average_delta hn',Chart.error] using ht

end Melting.Upper

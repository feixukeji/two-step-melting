import Melting.Fine.Tiling

/-! A variational formula for the infinite-volume spectral quadratic
form. The denominator includes one empty row and column. -/
noncomputable section
open Orientation Filter Real Finset
open scoped Topology
namespace Melting.Fine

variable {w β : ℝ}

def rates (w β : ℝ) (k : V) (ξ : Pol) : Set ℝ :=
  {r | ∃ x n, r = power w β k ξ (box x n) / (n+2:ℝ)^2}

def intensity (w β : ℝ) (k : V) (ξ : Pol) := sSup (rates w β k ξ)

lemma rate_le (hw : 0 < w) (hb : 0 < β) (k : V) (ξ : Pol) :
    ∀ r ∈ rates w β k ξ, r ≤ (∑ i, ‖ξ i‖^2) / (β*w) := by
  rintro r ⟨x,n,rfl⟩
  rw [div_le_iff₀ (by positivity)]
  apply (power_le hw hb _ _ _).trans
  have hh : ((faces (box x n)).card:ℝ) ≤ (n+2:ℝ)^2*2 := by exact_mod_cast faces_le x n
  apply (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ ∑ i, ‖ξ i‖^2))
    (mul_pos hb hw).le) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  ring

lemma le_intensity (hw : 0 < w) (hb : 0 < β) (k : V) (ξ : Pol) (x : T) (n : ℕ) :
    power w β k ξ (box x n) / (n+2:ℝ)^2 ≤ intensity w β k ξ :=
  le_csSup ⟨_,rate_le hw hb k ξ⟩ ⟨x,n,rfl⟩

theorem intensity_bounds (hw : 0 < w) (hb : 0 < β) (k : V) (ξ : Pol) :
    0 ≤ intensity w β k ξ ∧ intensity w β k ξ ≤ (∑ i, ‖ξ i‖^2) / (β*w) :=
  ⟨(div_nonneg (power_nonneg hw hb _ _ _) (sq_nonneg _)).trans
    (le_intensity hw hb k ξ 0 0),
    csSup_le ⟨_,0,0,rfl⟩ (rate_le hw hb k ξ)⟩

private lemma tile_ratio (m : ℕ) :
    Tendsto (fun n : ℕ => (↑(n/(m+2) : ℕ) : ℝ)/(n+1)) atTop (𝓝 (1/(m+2:ℝ))) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_mod_div_atTop_nhds_zero_nat (m := m+2) (by omega))
  have hh := (h.div_const (m+2:ℝ)).mul (tendsto_natCast_div_add_atTop (1:ℝ))
  rw [sub_zero,mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hd : (↑(n%(m+2) : ℕ) : ℝ) + (m+2:ℝ)*↑(n/(m+2) : ℕ) = n := by
    exact_mod_cast Nat.mod_add_div n (m+2)
  field_simp
  linarith

private lemma padded_ratio :
    Tendsto (fun n : ℕ => (n+2:ℝ)/(n+1)) atTop (𝓝 1) := by
  have hh := tendsto_add_mul_div_add_mul_atTop_nhds (2:ℝ) 1 1 (one_ne_zero (α := ℝ))
  simpa [add_comm] using hh

theorem intensity_limit (hw : 0 < w) (hb : 0 < β) (k : V) (ξ : Pol) :
    BoxLimit (fun Λ => power w β k ξ Λ / Λ.card) (intensity w β k ξ) := by
  intro x
  simp only [box_size,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  rw [tendsto_order]
  constructor
  · intro r hr
    obtain ⟨_,⟨y,m,rfl⟩,hm⟩ := exists_lt_of_lt_csSup
      (s := rates w β k ξ) ⟨_,0,0,rfl⟩ hr
    have hh := ((tile_ratio m).pow 2).mul_const (power w β k ξ (box y m))
    rw [div_pow,one_pow,one_div,inv_mul_eq_div] at hh
    filter_upwards [hh.eventually_const_lt hm] with n hn
    apply hn.trans_le
    rw [div_pow,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (tile_bound hw hb _ _ _ _ _ _) (sq_nonneg _)
  · intro r hr
    have hh := (padded_ratio.pow 2).const_mul (intensity w β k ξ)
    rw [one_pow,mul_one] at hh
    filter_upwards [hh.eventually_lt_const hr] with n hn
    apply lt_of_le_of_lt _ hn
    rw [div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mp
      (le_intensity hw hb k ξ (x n) n)) (sq_nonneg _)

def form (M : Mat) (ξ : Pol) : ℂ := ∑ i, ∑ j, star (ξ i) * M i j * ξ j

theorem form_limit (hw : 0 < w) (hb : 0 < β) (k : V) (ξ : Pol) :
    BoxLimit (fun Λ => form (spectrum w β k Λ) ξ) (intensity w β k ξ : ℂ) := by
  intro x
  simp only [form,spectrum,spectrum_form _ _ (admissible_quadratic hw) hb]
  exact (Complex.continuous_ofReal.tendsto _).comp (intensity_limit hw hb k ξ x)

def basisPol (i : Axis) : Pol := fun j => if i = j then 1 else 0
def recover (f : Pol → ℂ) : Mat := Matrix.of fun i j =>
  let u := basisPol i
  let v := basisPol j
  ((f (u+v) - f (u-v)) -
    Complex.I * (f (u + Complex.I • v) - f (u - Complex.I • v))) / 4

lemma recover_form (M : Mat) : recover (form M) = M := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    norm_num [recover,form,Fin.sum_univ_two,basisPol,Complex.star_def] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

lemma recover_continuous : Continuous recover := by
  apply continuous_matrix
  intro i j
  simp only [recover,Matrix.of_apply]
  fun_prop

def bulkSpectrum (w β : ℝ) (k : V) := recover (fun ξ => (intensity w β k ξ : ℂ))

/-- The thermodynamic limit exists at every frequency and temperature. -/
theorem spectrum_limit (hw : 0 < w) (hb : 0 < β) (k : V) :
    BoxLimit (spectrum w β k) (bulkSpectrum w β k) := by
  intro x
  have hh : Tendsto (fun n => form (spectrum w β k (box (x n) n)))
      atTop (𝓝 (fun ξ => (intensity w β k ξ : ℂ))) :=
    tendsto_pi_nhds.mpr fun ξ => form_limit hw hb k ξ x
  simpa only [Function.comp_def,recover_form,bulkSpectrum] using (recover_continuous.tendsto _).comp hh

lemma form_bulk (hw : 0 < w) (hb : 0 < β) (k : V) (ξ : Pol) :
    form (bulkSpectrum w β k) ξ = (intensity w β k ξ : ℂ) := by
  have hc : Continuous fun M : Mat => form M ξ := by
    unfold form
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_const.mul (continuous_id.matrix_elem i j)).mul continuous_const
  exact tendsto_nhds_unique ((hc.tendsto _).comp (spectrum_limit hw hb k 0))
    (form_limit hw hb k ξ 0)

theorem bulk_bound (hw : 0 < w) (hb : 0 < β) (k : V) :
    MatrixBound (bulkSpectrum w β k) (1 / (β*w)) := by
  intro ξ
  change (form _ _).im = 0 ∧ 0 ≤ (form _ _).re ∧ (form _ _).re ≤ _
  rw [form_bulk hw hb]
  simpa [one_div,div_eq_inv_mul] using intensity_bounds hw hb k ξ

theorem bulk_zero (hw : 0 < w) (hb : 0 < β) : bulkSpectrum w β 0 = 0 := by
  apply tendsto_nhds_unique (spectrum_limit hw hb 0 0)
  simp [spectrum,spectrum_zero]

end Melting.Fine

import Melting.Upper.Chart

/-! Estimate (12) on every complex ball of fixed radius about an arbitrary
real center. The local chart agrees with the real saddle at every real
point of its domain. Constants are uniform for 1 ≤ κ ≤ K. -/
noncomputable section
open Orientation Real Filter
namespace Melting.Upper

variable {κ K : ℝ} {g : V}

/-- q is measured in units of the sum. The chart itself takes offsets
from the real mean, in units of one summand. -/
def delta (κ : ℝ) (g : V) (n : ℕ) (q : CV) :=
  (n:ℝ)⁻¹ • (q - liftR ((n:ℝ) • mean κ g))

def Chart.error (c : Chart κ K g) (n : ℕ) (b : T) (q : CV) :=
  let d := delta κ g n q
  (n:ℂ) * W κ n b * Complex.exp (pair (c.h d) (vec b) - n * c.l d) / c.a d - 1

lemma Chart.amp_rel (c : Chart κ K g) {d : CV} (hd : ‖d‖ ≤ chartRadius K) :
    1/2 ≤ ‖c.a d / (amp κ g:ℂ)‖ := by
  have h := (c.amplitude d hd).trans (chart_small hd)
  linarith [norm_sub_norm_le (1:ℂ) (c.a d / (amp κ g:ℂ)),
    norm_sub_rev (1:ℂ) (c.a d / (amp κ g:ℂ)), norm_one (α := ℂ)]

lemma Chart.amp_ne (c : Chart κ K g) {d : CV} (hd : ‖d‖ ≤ chartRadius K) :
    c.a d ≠ 0 := by
  have h := c.amp_rel hd
  intro he
  rw [he,zero_div,norm_zero] at h
  norm_num at h

lemma Chart.holomorphic (c : Chart κ K g) {s : Set ℂ} (hs : IsOpen s) {f : ℂ → CV}
    (hf : DifferentiableOn ℂ f s) {n : ℕ}
    (hd : ∀ t ∈ s, ‖delta κ g n (f t)‖ ≤ chartRadius K) (b : T) :
    DifferentiableOn ℂ (fun t => c.error n b (f t)) s := by
  let a := fun t => delta κ g n (f t)
  have ha : DifferentiableOn ℂ a s := by unfold a delta; fun_prop
  obtain ⟨hh,hl,hA⟩ := c.holo s hs a ha hd
  have hp : DifferentiableOn ℂ (fun t => pair (c.h (a t)) (vec b)) s := by
    simp only [Function.comp_def] at hh
    unfold pair
    fun_prop
  exact ((DifferentiableOn.mul (differentiableOn_const _)
    (hp.sub (DifferentiableOn.mul (differentiableOn_const _) hl)).cexp).div hA
      (fun t h => c.amp_ne (hd t h))).sub (differentiableOn_const _)

lemma delta_norm (κ : ℝ) (g : V) (n : ℕ) (q : CV) :
    ‖delta κ g n q‖ = ‖q-liftR ((n:ℝ) • mean κ g)‖ / n := by
  rw [delta,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_eq_inv_mul]

private lemma perturb {x a : ℂ} (h : 1/2 ≤ ‖a‖) :
    ‖x/a - 1‖ ≤ 2*(‖x-1‖+‖a-1‖) := by
  have h0 : 0 < ‖a‖ := by linarith
  rw [div_sub_one (norm_pos_iff.mp h0),norm_div,div_le_iff₀ h0]
  apply (norm_sub_le_norm_sub_add_norm_sub x 1 a).trans
  rw [norm_sub_rev (1:ℂ) a]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ ‖x-1‖ + ‖a-1‖ by positivity)]

def uniformCost (K B : ℝ) :=
  2*(tubeConst (tubeBudget K (tiltCost K * B)) + chartCost K * B)

theorem Chart.estimate (c : Chart κ K g) (hk : 1 ≤ κ) (hu : κ ≤ K)
    {B : ℝ} (hB : 0 ≤ B) {n : ℕ} (hn : 0 < n)
    (h1 : B/n ≤ chartRadius K) (h2 : tubeScale K (tiltCost K * B) ≤ (n:ℝ))
    (q : CV) (hq : ‖q-liftR ((n:ℝ) • mean κ g)‖ ≤ B) (b : T) :
    ‖c.error n b q‖ ≤ uniformCost K B / n * (1+‖vec b - (n:ℝ) • mean κ g‖^2) := by
  let d := delta κ g n q
  let A : CV → ℂ := fun _ => log (amp κ g)
  have hd : ‖d‖ ≤ B/n := by
    rw [show d = _ from rfl,delta_norm]
    gcongr
  have h := hd.trans h1
  have ht := tilt_pos K
  have hr := mul_nonneg ht.le hB
  have hb : ‖c.h d-liftR g‖ ≤ tiltCost K * B / n := by
    rw [mul_div_assoc]
    exact (c.bound d h).trans (mul_le_mul_of_nonneg_left hd ht.le)
  have hx := tube_limit hk hu hr h2 g (A := A) hb rfl
    (by simp only [A,sub_self,norm_zero]; positivity) b
  have hp := (ampMin_pos _).trans_le (amp_lower hk hu g)
  have ha : (amp κ g:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : c.error n b q =
      ratio n (W κ n b) (vec b) (localEll κ g) A (c.h d) /
        (c.a d / (amp κ g:ℂ)) - 1 := by
    change (n:ℂ) * W κ n b * Complex.exp (pair (c.h d) (vec b) - n * c.l d) / c.a d - 1 = _
    rw [c.cumulant,ratio,tilted,show A (c.h d) = (log (amp κ g):ℂ) from rfl,Complex.exp_neg,
      ← Complex.ofReal_exp,exp_log hp]
    have ha' := c.amp_ne h
    push_cast
    field_simp
  rw [he]
  apply (perturb (c.amp_rel h)).trans
  have hm := chartCost_nonneg K
  have hc := (c.amplitude d h).trans (mul_le_mul_of_nonneg_left hd hm)
  apply (mul_le_mul_of_nonneg_left (add_le_add hx hc) (by norm_num : (0:ℝ) ≤ 2)).trans
  unfold uniformCost
  have hn' : (0:ℝ) < n := by positivity
  field_simp
  linarith only [show 0 ≤ chartCost K*B*‖vec b - (n:ℝ) • mean κ g‖^2 by positivity]

/-- A single threshold and constant for all real centers, all atoms and
every complex perturbation of size at most B. In particular take B=10
in dual lattice coordinates, or increase B for a change of norm. -/
theorem uniform_local_limit (K B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ κ : ℝ, 1 ≤ κ → κ ≤ K → ∀ q₀ : V,
      ∃ (g : V) (c : Chart κ K g), (n:ℝ) • mean κ g = q₀ ∧
        (∀ q : CV, ‖q-liftR q₀‖ ≤ B → ‖delta κ g n q‖ ≤ chartRadius K) ∧
        (∀ b : T, ∀ q : CV, ‖q-liftR q₀‖ ≤ B →
          ‖c.error n b q‖ ≤ C / n * (1+‖vec b - q₀‖^2)) ∧
        (∀ (s : Set ℂ), IsOpen s → ∀ f : ℂ → CV, DifferentiableOn ℂ f s →
          (∀ t ∈ s, ‖f t-liftR q₀‖ ≤ B) → ∀ b, DifferentiableOn ℂ (fun t => c.error n b (f t)) s) := by
  have hp : 0 < uniformCost K B := by
    have h := chartCost_nonneg K
    have ht : 0 < tubeConst (tubeBudget K (tiltCost K*B)) :=
      lt_of_lt_of_le (by positivity) (le_max_right _ _)
    unfold uniformCost; positivity
  refine ⟨uniformCost K B,hp,?_⟩
  apply eventually_atTop.1
  have hs := (tendsto_const_div_atTop_nhds_zero_nat B).eventually_lt_const (chart_pos K)
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (tubeScale K (tiltCost K * B)))
  filter_upwards [hs,ht,eventually_gt_atTop (0:ℕ)] with n hn h2 hn' κ hk hu q₀
  obtain ⟨g,hg⟩ := mean_onto hk ((n:ℝ)⁻¹ • q₀)
  have he : (n:ℝ) • mean κ g = q₀ := by rw [hg,smul_inv_smul₀ (by positivity)]
  obtain ⟨c⟩ := chart_exists hk hu g
  have hr (q : CV) (hq : ‖q-liftR q₀‖ ≤ B) : ‖delta κ g n q‖ ≤ chartRadius K := by
    rw [delta_norm,he]
    exact (div_le_div_of_nonneg_right hq (Nat.cast_nonneg _)).trans hn.le
  refine ⟨g,c,he,hr,?_,fun s hs f hf h b => c.holomorphic hs hf (fun t ht => hr _ (h t ht)) b⟩
  intro b q hq
  rw [← he] at hq ⊢
  exact c.estimate hk hu hB hn' hn.le h2 q hq b

end Melting.Upper

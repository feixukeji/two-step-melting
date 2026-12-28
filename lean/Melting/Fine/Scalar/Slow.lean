import Melting.Fine.Scalar.Independence

/-! Slowly varying multipliers commute asymptotically with operators
whose action in the interior has a fixed finite range. -/
noncomputable section
open Orientation Filter Real Finset
open Melting.Upper (grid_symm grid_triangle grid_self square mem_square)
open scoped RealInnerProductSpace Classical Topology
namespace Melting.Fine.Scalar
local notation "ρ" => Melting.Upper.grid
variable {n m d : ℕ} {B C : ℝ} {X : Field n m}

def mult (a : T → ℝ) (n : ℕ) : Output n →ₗ[ℝ] Output n where
  toFun v := WithLp.toLp 2 fun i => a i.1 * v i
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

lemma mult_apply (a : T → ℝ) (X : Output n) (i : Index n) :
    mult a n X i = a i.1 * X i := rfl
lemma mult_le {a : T → ℝ} (ha : ∀ x, |a x| ≤ 1) (X : Output n) : ‖mult a n X‖ ≤ ‖X‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  exact sum_le_sum fun i _ => sq_le_sq.mpr (by
    rw [mult_apply,abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (ha _))

lemma Centered.mult {a : T → ℝ} (ha : ∀ x, |a x| ≤ 1) (h : Centered d B X) :
    Centered d B (Scalar.mult a n ∘ X) := by
  refine ⟨h.nn,?_,?_,?_⟩
  · intro ω i
    rw [Function.comp_apply,mult_apply,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans (h.bound _ _)
  · intro i
    simp only [Function.comp_apply,mult_apply,avg_mul,h.zero,mul_zero]
  · intro i ω η he
    simp only [Function.comp_apply,mult_apply,h.localAt i ω η he]

structure Slow (a : Point → T → ℝ) : Prop where
  bound : ∀ s x, |a s x| ≤ 1
  small : ∀ d, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in bulk, ∀ x y, ρ x y ≤ d → |a s x-a s y| ≤ ε

abbrev Operators := ∀ n, Output n →ₗ[ℝ] Output n
abbrev Ops := ∀ s : Point, Output s.2.1 →ₗ[ℝ] Output s.2.1
def act (D : Ops) (F : Family) : Family := fun s => D s ∘ F s
def fixed (D : Operators) : Ops := fun s => D s.2.1
def wave (a : Point → T → ℝ) : Ops := fun s => mult (a s) _
def Nonexpanding (D : Ops) := ∀ s X, ‖D s X‖ ≤ ‖X‖
lemma Slow.contract {a} (h : Slow a) : Nonexpanding (wave a) :=
  fun s => mult_le (h.bound s)

lemma act_add (D : Ops) (F G : Family) : act D (F+G) = act D F + act D G := by
  funext s ω; exact map_add _ _ _
lemma act_sub (D : Ops) (F G : Family) : act D (F-G) = act D F - act D G := by
  funext s ω; exact map_sub _ _ _
lemma act_smul (D : Ops) (a : Point → ℝ) (F : Family) :
    act D (fun s => a s • F s) = fun s => a s • act D F s := by
  funext s ω; exact map_smul (D s) (a s) (F s ω)

variable {D : Ops} {F G H : Family} {a : Point → T → ℝ}
lemma Nonexpanding.rms (h : Nonexpanding D) (F : Family) (s) :
    Scalar.rms (act D F s) ≤ Scalar.rms (F s) := by
  simpa only [one_mul] using rms_mono (X := act D F s) (Y := F s) zero_le_one
    (fun ω => by rw [one_mul]; exact h _ _)
lemma Nonexpanding.dist (h : Nonexpanding D) (F G : Family) (s) :
    Scalar.rms (act D F s-act D G s) ≤ Scalar.rms (F s-G s) := by
  have ht := h.rms (F-G) s
  rw [act_sub] at ht
  exact ht
lemma Near.act (h : Near F G) (hc : Nonexpanding D) : Near (Scalar.act D F) (Scalar.act D G) :=
  fun ε he => (h ε he).mono fun s hs => (hc.dist _ _ s).trans hs

lemma Bounded.act (h : Bounded F) (hc : Nonexpanding D) : Bounded (Scalar.act D F) := by
  obtain ⟨B,hB,h⟩ := h
  exact ⟨B,hB,h.mono fun s hs => (hc.rms _ s).trans hs⟩

lemma choose_small (C : ℝ) {ε : ℝ} (he : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ C*δ ≤ ε := by
  let δ := min 1 (ε/(|C|+1))
  have hd : 0 < δ := by unfold δ; positivity
  have ht := (le_div_iff₀ (by positivity : 0 < |C|+1)).mp (min_le_right 1 (ε/(|C|+1)))
  change δ*(|C|+1) ≤ ε at ht
  exact ⟨δ,hd,min_le_left _ _,by linarith [mul_le_mul_of_nonneg_right (le_abs_self C) hd.le]⟩

lemma rms_apply {L : Output n →ₗ[ℝ] Output n} {Y : Field n m}
    (h : ∀ x, ‖L x‖ ≤ ‖x‖) : rms (L ∘ X-L ∘ Y) ≤ rms (X-Y) := by
  simpa only [one_mul] using rms_mono (X := L ∘ X-L ∘ Y) (Y := X-Y) zero_le_one
    (fun ω => by simp only [Pi.sub_apply,Function.comp_apply,← map_sub,one_mul]; exact h _)

lemma stencil.error {D : Output n →ₗ[ℝ] Output n} (hD : stencil d D)
    {a : T → ℝ} {δ : ℝ} (hd : 0 ≤ δ) (ha : ∀ x y, ρ x y ≤ d → |a x-a y| ≤ δ)
    (i : Index n) (hi : Deep d i.1) (v : Output n) (hb : 0 ≤ B) (hv : Uniform B v) :
    |(D (mult a n v) - mult a n (D v)) i| ≤ ‖row D i‖ * (√(volumeBound d)*(δ*B)) := by
  rw [PiLp.sub_apply,mult_apply,← smul_eq_mul,← PiLp.smul_apply,← map_smul,← PiLp.sub_apply,
    ← map_sub]
  apply hD.local_bound _ hi _ (mul_nonneg hd hb)
  intro j hj
  rw [PiLp.sub_apply,mult_apply,PiLp.smul_apply,smul_eq_mul,← sub_mul,abs_mul,abs_sub_comm]
  exact mul_le_mul (ha _ _ (mem_filter.mp hj).2) (hv _) (abs_nonneg _) hd

lemma stencil.approx {L D : Output n →ₗ[ℝ] Output n} {l : ℕ} {δ : ℝ}
    (hl : ∀ X, ‖L X‖ ≤ ‖X‖) (hh : ∀ x, Deep l x → ∀ i, ‖row L (x,i) - row D (x,i)‖ ≤ δ)
    (hd : 0 ≤ δ) (hn : 2*l ≤ n) (h : Centered d B X) :
    rms (L ∘ X - restrictDeep l ∘ D ∘ X) ≤
      6*(varianceScale d B*δ)+border n l*varianceScale d B := by
  have hv := varianceScale_nn d h.nn
  apply rms_interior (mul_nonneg hv hd) hv hn
  · intro i hi
    have he (ω) : (L ∘ X - restrictDeep l ∘ D ∘ X) ω i = ⟪row L i - row D i,X ω⟫ := by
      rw [Pi.sub_apply,Function.comp_apply,Function.comp_apply,Function.comp_apply,
        PiLp.sub_apply,restrict_in hi,inner_sub_left,row_eq,row_eq]
    simp_rw [he]
    exact (h.variance _).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (hh _ hi i.2) hv) _)
  intro i hi
  have he (ω) : (L ∘ X - restrictDeep l ∘ D ∘ X) ω i = ⟪row L i,X ω⟫ := by
    rw [Pi.sub_apply,Function.comp_apply,Function.comp_apply,PiLp.sub_apply,restrict_out hi,
      sub_zero,row_eq]
  simp_rw [he]
  exact (h.variance _).trans (pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right hv (row_norm hl _)) _)

lemma stencil.uniform {L D : Output n →ₗ[ℝ] Output n} {δ : ℝ}
    (hl : ∀ X, ‖L X‖ ≤ ‖X‖) (hD : stencil d D)
    (hh : ∀ x, Deep d x → ∀ i, ‖row L (x,i) - row D (x,i)‖ ≤ δ)
    (hd : δ ≤ 1) (v : Output n) (hb : 0 ≤ B) (hv : Uniform B v) :
    Uniform (2*(√(volumeBound d)*B)) (restrictDeep d (D v)) := by
  intro i
  by_cases hi : Deep d i.1
  · rw [restrict_in hi]
    apply (hD.local_bound _ hi _ hb fun _ _ => hv _).trans
    have ht := hh _ hi i.2
    have hh := norm_le_norm_sub_add (row D i) (row L i)
    rw [norm_sub_rev] at hh
    exact mul_le_mul_of_nonneg_right (by linarith [row_norm hl i]) (by positivity)
  rw [restrict_out hi,abs_zero]; positivity

end Melting.Fine.Scalar

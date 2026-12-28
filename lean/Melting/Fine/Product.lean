import Melting.Fine.Kernel

/-! Restrict the centered second-moment kernel to independent copies.
The two signs of the last copy cancel all mixed terms. -/
noncomputable section
open Orientation MeasureTheory Real Finset
namespace Melting.Fine

variable {w β : ℝ} {Λ : Region} {k : V} {ξ : Pol}

def amp (Λ : Region) (k : V) (ξ : Pol) (p : Sample Λ) :=
  amplitude k ξ Λ (state Λ p)

lemma amp_inv (p : Sample Λ) : amp Λ k ξ (-p) = -amp Λ k ξ p := by
  have he (t : T) : lat (-t) = -lat t := by simpa using lat_sub 0 t
  simp [amp,amplitude,qHat,state,q_inv,he,coord,← neg_ite,
    sum_neg_distrib]

lemma amp_int (hw : 0 < w) (hb : 0 < β) :
    Integrable (fun p => law Λ w β p * ‖amp Λ k ξ p‖^2) (reference Λ) := by
  simp_rw [amp,complex_sq,amplitude_re,amplitude_im,mul_add]
  exact ((Controlled.face _ _).moment (admissible_quadratic hw) hb 0 0 2).add
    ((Controlled.face _ _).moment (admissible_quadratic hw) hb 0 0 2)

lemma remove_copy (hw : 0 < w) (hb : 0 < β) (A B : ℝ)
    (h : ∀ n : ℕ, ∀ z : Fin n → Sample Λ,
      0 ≤ ∑ i, ∑ j, law Λ w β (z i-z j) * (A-B*‖amp Λ k ξ (z i-z j)‖^2)) :
    0 ≤ A-B*power w β k ξ Λ := by
  have hq := admissible_quadratic hw
  let D := law Λ w β
  let f := fun p : Sample Λ => D p * A - B * (D p * ‖amp Λ k ξ p‖^2)
  have hi : Integrable D (reference Λ) := integrable_density _ _ _ _ hq hb
  have hi' := amp_int (Λ := Λ) (k := k) (ξ := ξ) hw hb
  have hh : 0 ≤ ∫ p, f p ∂reference Λ := by
    apply Orientation.Joint.positive_integral
    · have hm : Measurable D := measurable_density _ _ _ _ _ _
      have ha : Measurable (amp Λ k ξ) := by
        apply measurable_from_prod_countable_right
        intro m
        exact measurable_const (a := amp Λ k ξ (m,0))
      exact (hm.mul_const _).sub (measurable_const.mul (hm.mul (ha.norm.pow_const _)))
    · exact (hi.mul_const A).sub (hi'.const_mul _)
    · intro m p
      simp [f,D,law,amp,amplitude,state,qHat,gauge_density,gauge_q]
    · intro p
      simp only [f,D,law,density_inv hq,amp_inv,norm_neg]
    · intro n z
      simpa only [f,D,mul_sub,mul_left_comm B] using h n z
  unfold f at hh
  rw [integral_sub (hi.mul_const A) (hi'.const_mul _),integral_mul_const,
    integral_const_mul] at hh
  rw [sub_nonneg,power,avg,gibbs,resample,← mul_div_assoc,
    div_le_iff₀ (mass_pos Λ 0 0 0 hq hb (vacuum_allowed hq)),mul_comm A]
  exact sub_nonneg.mp hh

variable {I : Type} [DecidableEq I]

def productKernel (w β : ℝ) (k : V) (ξ : Pol) (Λ : Region) (u : I → ℂ)
    (s : Finset I) (C : ℝ) (z : I → Sample Λ) : ℝ :=
  (∏ a ∈ s, law Λ w β (z a)) * (C - ‖∑ a ∈ s, u a * amp Λ k ξ (z a)‖^2)

def PositiveCopies (w β : ℝ) (k : V) (ξ : Pol) (Λ : Region) (u : I → ℂ)
    (s : Finset I) (C : ℝ) :=
  ∀ (J : Type) [Fintype J] (x : J → I → Sample Λ),
    0 ≤ ∑ i, ∑ j, productKernel w β k ξ Λ u s C (x i - x j)

variable {s : Finset I} {u : I → ℂ} {C : ℝ} {a : I}

private lemma symmetric_pair (x y : ℂ) (c d r : ℝ) :
    r*d*(c - ‖x+y‖^2) + r*d*(c - ‖-x+y‖^2) =
      2*(r*(d*(c-‖y‖^2) - d*‖x‖^2)) := by
  rw [neg_add_eq_sub,← norm_sub_rev x y]
  linear_combination -r*d * parallelogram_law_with_norm ℝ x y

private lemma insert_pair (hw : 0 < w) (ha : a ∉ s) (hu : ‖u a‖ = 1)
    (x : I → Sample Λ) (p : Sample Λ) :
    productKernel w β k ξ Λ u (insert a s) C (Function.update x a p) +
      productKernel w β k ξ Λ u (insert a s) C (Function.update x a (-p)) =
    2 * (law Λ w β p * (productKernel w β k ξ Λ u s C x -
      (∏ i ∈ s, law Λ w β (x i)) * ‖amp Λ k ξ p‖^2)) := by
  have hp (q : Sample Λ) :
      productKernel w β k ξ Λ u (insert a s) C (Function.update x a q) =
      law Λ w β q * (∏ i ∈ s, law Λ w β (x i)) *
        (C - ‖u a * amp Λ k ξ q + ∑ i ∈ s, u i * amp Λ k ξ (x i)‖^2) := by
    have he (i) (hi : i ∈ s) : Function.update x a q i = x i :=
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    rw [productKernel,prod_insert ha,sum_insert ha,Function.update_self,
      prod_congr rfl (fun i h => congrArg _ (he i h)),
      sum_congr rfl (fun i h => congrArg (fun p => u i * amp Λ k ξ p) (he i h))]
  rw [hp,hp,amp_inv,mul_neg,show law Λ w β (-p) = law Λ w β p from
    density_inv (admissible_quadratic hw) β p,symmetric_pair,norm_mul,hu,one_mul,productKernel]

private lemma regroup {J N : Type} [Fintype J] [Fintype N] (f : N → J → N → J → ℝ) :
    (∑ i : N × J, ∑ j : N × J, f i.1 i.2 j.1 j.2) =
      ∑ i, ∑ j, ∑ a, ∑ b, f i a j b := by
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl; intros; rw [sum_comm]

set_option maxHeartbeats 650000 in
private lemma remove_index (hw : 0 < w) (hb : 0 < β) (ha : a ∉ s) (hu : ‖u a‖ = 1)
    (h : PositiveCopies w β k ξ Λ u (insert a s) C) :
    PositiveCopies w β k ξ Λ u s (C - power w β k ξ Λ) := by
  intro J _ x
  let K := productKernel w β k ξ Λ u
  let A := ∑ i, ∑ j, K s C (x i - x j)
  let B := ∑ i, ∑ j, ∏ b ∈ s, law Λ w β ((x i - x j) b)
  have hh (n : ℕ) (z : Fin n → Sample Λ) :
      0 ≤ ∑ i, ∑ j, ∑ l, ∑ m, K (insert a s) C
        (Function.update (x l - x m) a (z i-z j)) := by
    rw [← regroup (J := J) (N := Fin n)
      (fun i l j m => K (insert a s) C (Function.update (x l - x m) a (z i-z j)))]
    have e (i j : Fin n × J) : Function.update (x i.2 - x j.2) a (z i.1-z j.1) =
        Function.update (x i.2) a (z i.1) - Function.update (x j.2) a (z j.1) := by
      funext b; by_cases hb : b = a <;> simp [hb]
    simp_rw [e]
    exact h (Fin n × J) (fun i => Function.update (x i.2) a (z i.1))
  have hi : 0 ≤ A - B * power w β k ξ Λ := by
    apply remove_copy (Λ := Λ) (k := k) (ξ := ξ) hw hb
    intro n z
    have hh' := add_nonneg (hh n z) (hh n (-z))
    simp only [Pi.neg_apply,show ∀ i j, -z i - -z j = -(z i-z j) by intros; abel,
      ← sum_add_distrib] at hh'
    unfold K at hh'
    simp_rw [insert_pair hw ha hu,← mul_sum, sum_sub_distrib,← sum_mul] at hh'
    exact nonneg_of_mul_nonneg_right hh' (by norm_num : (0:ℝ) < 2)
  unfold A B K productKernel at hi
  simp only [productKernel,sub_right_comm C (power _ _ _ _ _),mul_sub,sum_sub_distrib,
    ← sum_mul] at hi ⊢
  exact hi

theorem copies_bound (hw : 0 < w) (hb : 0 < β) (hu : ∀ a, ‖u a‖ = 1)
    (h : PositiveCopies w β k ξ Λ u s C) : s.card * power w β k ξ Λ ≤ C := by
  induction s using Finset.induction_on generalizing C with
  | empty =>
    simpa [productKernel] using h Unit (fun _ => 0)
  | @insert a s ha ih =>
    have hh := ih (remove_index hw hb ha (hu a) h)
    rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
    linarith

end Melting.Fine

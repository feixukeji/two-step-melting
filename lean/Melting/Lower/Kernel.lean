import Melting.Lower.Phase

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

open Orientation.Joint (Compare damp branchCost total)
variable [d₀ : Regime] {Λ : Region} {n : ℕ} {t β K D M : ℝ}

def target (t : ℝ) := 4 * stressCost * ((2704+t)*72)
def coreMin (t : ℝ) (n a : ℕ) := loss + t + (2704+t)*(4*n+72*a+5000)
def chargeCost (t : ℝ) := 2613600 * exp (-t/2)

omit d₀ in
lemma target_pos (ht : 8 ≤ t) : 0 < target t := by
  have := stressCost_pos
  have : 0 < t := by linarith
  unfold target; positivity

omit d₀ in
lemma coreMin_pos (ht : 8 ≤ t) (n a : ℕ) : 0 < coreMin t n a := by
  have := loss_pos
  have : 0 < t := by linarith
  unfold coreMin; positivity

lemma damp_bound {F : Finset Face} {b : Block} (ht : 8 ≤ t)
    (h : terminal F (coreMin t n d₀.shift) n b) :
    |b.K * exp (-1 * count n b / (4*(stressCost / target t)))| ≤
      exp (-t*(weightSq F b.q + total n b.S)) ∧
    exp (-t*(weightSq F b.q + total n b.S)) ≤ 1/4 := by
  obtain ⟨hl,hk⟩ := terminal_bounds h
  constructor
  · rw [abs_mul,abs_of_pos (exp_pos _)]
    apply (mul_le_mul_of_nonneg_right hk (exp_nonneg _)).trans
    have hc := stressCost_pos
    have hL := target_pos ht
    have he : -1 * count n b / (4*(stressCost / target t)) =
        -((2704+t)*72)*(count n b:ℝ) := by
      field_simp
      unfold target; ring
    rw [← exp_add,exp_le_exp,he,coreMin]
    linarith only [mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 2704+t)]
  · have hh : 1 ≤ weightSq F b.q := (show (1:ℝ) ≤ b.S.card by
      exact_mod_cast card_pos.mpr h.1.1).trans (card_weight h.1)
    rw [neg_mul,exp_neg,one_div,inv_le_inv₀ (by positivity) (by norm_num)]
    apply le_trans _ (add_one_le_exp _)
    nlinarith [mul_nonneg (show 0 ≤ t by linarith) (Nat.cast_nonneg (α := ℝ) (total n b.S))]

def observable (Λ : Region) (β K : ℝ) (s : Slot Λ → ℝ)
    (H : Face → V) (k : Face → ℝ) (z : Config) :=
  probe (faces Λ) (field H k) (charge z) + ∑ e, s e * rows Λ β K z e

def Active (Λ : Region) (z : Config) :=
  (∀ e, e ∉ edges Λ → z.1.2 e = 0) ∧ (∀ e, e ∉ edges Λ → z.2 e = 0) ∧
  (∀ e, e ∉ edges Λ → B z.1 e = 0)

lemma charge_outside {z : Config} (hz : Active Λ z) (f : Face) (hf : f ∉ faces Λ) :
    charge z f = 0 := by
  have h : burgers z f = 0 := inactive_curl _ (Λ := Λ)
    (fun e he => by simp [hz.1 _ he,hz.2.1 _ he]) _ hf
  simp [charge,h,c,inactive_curl _ hz.2.1 _ hf]

lemma charge_neutral {z : Config} (hz : Active Λ z) : ∑ f ∈ faces Λ, charge z f = 0 := by
  have h := Melting.neutral z
    ((edges Λ).finite_toSet.subset fun e he => by_contra fun h => he (hz.1 _ h))
    ((edges Λ).finite_toSet.subset fun e he => by_contra fun h => he (hz.2.1 _ h))
  unfold c burgers at h
  rw [finsum_eq_sum_of_support_subset _ (s := faces Λ) (fun f hf =>
    by_contra fun hn => hf (inactive_curl _ hz.2.1 f hn)),
    finsum_eq_sum_of_support_subset _ (s := faces Λ) (fun f hf =>
    by_contra fun hn => hf (inactive_curl _ (Λ := Λ)
      (fun e he => by simp [hz.1 _ he,hz.2.1 _ he]) f hn))] at h
  apply Prod.ext
  · cases hm : d₀.scalar <;> simp [Prod.fst_sum,charge,hm]
    exact h.2
  · rw [Prod.snd_sum]; exact h.1

theorem kernel (ht : 8 ≤ t) (hn : wide n) (hb : 0 < β) (hβ : target t ≤ β * unitScale^2)
    (hk : target t ≤ K) {u : ℝ} (hu : coreMin t n d₀.shift ≤ u)
    (hd : coreMin t n d₀.shift ≤ D) (s : Slot Λ → ℝ) {H : Face → V} {k : Face → ℝ}
    (A : Modular H k M) {N : ℕ} (z : Fin N → Config) (hz : ∀ i, Active Λ (z i)) :
    Compare (fun i j => exp (-normDiff (fun i => rows Λ β K (z i)) i j / 2) *
      ∏ f ∈ faces Λ, exp (-penalty u D f (charge (z i) f - charge (z j) f)))
      (fun i => observable Λ β K s H k (z i)) (chargeCost t * M + ∑ e, s e^2) := by
  let p : Frame (faces Λ) N := {
    q := fun i => charge (z i)
    kernel := fun i j => exp (-normDiff (fun i => rows Λ β K (z i)) i j / 2)
    phase := fun i => observable Λ β K s H k (z i)
    outside := fun i => charge_outside (hz i)
    total := fun i => charge_neutral (hz i)
    allow := fun i f h => by simp [charge,h] }
  apply separation (p := p) (r := chargeCost t * M + ∑ e, s e^2) hu hd n
  intro B hp hs hv
  obtain ⟨tests⟩ := simultaneous hn hs hv
  obtain ⟨W⟩ := gram tests hb (target_pos ht) hβ hk z (fun i => (hz i).2.2) (fun i => (hz i).2.1)
  let a (i : ↥B) := i.val.K
  let Z := damp a (testsPer n B) 1 (stressCost / target t)
  have hh (i : ↥B) := damp_bound ht (hv i i.property)
  obtain ⟨δ,he,hc⟩ := phase_cost A hp hv Z ht (fun i => (hh i).1)
  have hρ (i : ↥B) : labels B i ≠ 0 := by
    have h := (hv i i.property).1
    exact fun he => h.2.2.2 _ h.root_mem (congrFun he _)
  rw [gas_eq]
  apply (branch_compare (K := a) W (div_pos stressCost_pos (target_pos ht)) hρ
    (fun i => restrictQ i.val.S) s _ δ (fun i => (hh i).1.trans (hh i).2) he).weaken
  exact add_le_add_left hc _
end Melting.Lower

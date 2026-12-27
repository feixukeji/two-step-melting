import Orientation.Joint.Sample
import Orientation.Joint.Vector

/-! An unconditional joint estimate before spatial regrouping of the charges. -/
noncomputable section
open Real
namespace Orientation.Joint

variable {ι : Type} [Fintype ι] {k : ι → ι → ℝ} {u : ι → ℝ} {r : ℝ}
  {w₀ β : ℝ} {w : Core}

lemma Compare.sum {α : Type} (D : Finset α) (g : α → ι → ι → ℝ)
    (h : ∀ a ∈ D, Compare (g a) u r) :
    Compare (fun i j => ∑ a ∈ D, g a i j) u r := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [Compare,waveSum]
  | @insert a D ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma project_charge (m : T) (hm : m ≠ 0) : ∃ l : T →+ ℤ, l m ≠ 0 := by
  by_cases h : m.1 = 0
  · exact ⟨AddMonoidHom.snd _ _,fun he => hm (Prod.ext h he)⟩
  · exact ⟨AddMonoidHom.fst _ _,h⟩

lemma lattice_smul (n : ℤ) (m : T) : lat (n • m) = (n:ℝ) • lat m := by
  ext <;> simp [lat,cart] <;> ring

def siteThreshold := 2 * localLoss + 8

lemma siteThreshold_pos : 0 < siteThreshold := by
  unfold siteThreshold localLoss
  linarith [lotteryMass_pos]

lemma site_small (hw : admissibleCore w₀ w) (hb : 0 < β) (ht : siteThreshold ≤ β*w₀)
    {m : T} (hm : m ≠ 0) (v : V) :
    |localK w β m| ≤ 1/4 ∧
    |localK w β m| * (-dot v (lat m))^2 ≤ exp (-(β*w₀)/2) * sq v := by
  rw [abs_of_nonneg (localK_nonneg _ _ _)]
  have hl : 0 ≤ localLoss := by unfold localLoss; linarith [lotteryMass_pos]
  unfold siteThreshold at ht
  have hW := lattice_gap hm
  have hu : localK w β m ≤ exp (-(β*w₀)/2 - sq (lat m)) := by
    apply (localK_bound hw hb hm).trans
    apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg' (lat m))]
  constructor
  · apply hu.trans
    rw [show -(β*w₀)/2 - sq (lat m) = -(β*w₀/2 + sq (lat m)) by ring,exp_neg,
      one_div,inv_le_inv₀ (by positivity) (by norm_num)]
    exact le_trans (by linarith) (add_one_le_exp _)
  · have h : (-dot v (lat m))^2 ≤ sq (lat m) * sq v := by
      unfold sq dot
      linarith only [sq_nonneg (v.1*(lat m).2 - v.2*(lat m).1)]
    apply (mul_le_mul hu h (sq_nonneg _) (exp_nonneg _)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg' _)
    apply (mul_le_mul_of_nonneg_left (show sq (lat m) ≤ exp (sq (lat m)) by
      linarith [add_one_le_exp (sq (lat m))]) (exp_nonneg _)).trans
    rw [← exp_add,sub_add_cancel]

theorem Compare.site (h : Compare k u r) (hw : admissibleCore w₀ w)
    (hb : 0 < β) (ht : siteThreshold ≤ β*w₀) (n : ℕ) (m : ι → T) (v : V) :
    Compare (fun i j => k i j * onsite w β (alphabet n) (m i - m j))
      (u + fun i => -dot v (lat (m i))) (r + 3/2 * exp (-(β*w₀)/2) * sq v) := by
  let D := (alphabet n).erase 0
  let g (a : T) (i j : ι) := ticket a * (k i j * pairAtom a (localK w β a) (m i - m j))
  have hsum : Compare (fun i j => ∑ a ∈ D, g a i j)
      (u + fun i => -dot v (lat (m i))) (r + 3/2 * exp (-(β*w₀)/2) * sq v) := by
    apply Compare.sum
    intro a ha
    have ha' := (Finset.mem_erase.mp ha).1
    obtain ⟨l,hl⟩ := project_charge a ha'
    obtain ⟨hz,hcost⟩ := site_small hw hb ht ha' v
    apply Compare.scale _ (ticket_pos a).le
    apply Compare.weaken (h.cluster m a l hl hz (-dot v (lat a)) ?_)
    · linarith only [hcost]
    · intro i j b he
      refine ⟨0,?_⟩
      have hp := congrArg lat he
      rw [lat_sub,lattice_smul] at hp
      have hv := congrArg (dot v) hp
      simp [dot] at hv ⊢
      linarith only [hv]
  have hvac := (h.vacuum (v := fun i => -dot v (lat (m i))) m
    (fun i j hij => by rw [hij])).weaken (le_add_of_nonneg_right
      (show 0 ≤ 3/2 * exp (-(β*w₀)/2) * sq v from mul_nonneg (by positivity) (sq_nonneg' _)))
  convert (hvac.scale (sub_nonneg.mpr (ticket_sum D))).add hsum using 1
  funext i j
  rw [onsite,local_mixture hw β _ (alphabet_zero n) (alphabet_neg n),mul_add,Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun a _ => by unfold g; ring

theorem site_comparison (hw : admissibleCore w₀ w) (hb : 0 < β)
    (ht : siteThreshold ≤ β*w₀) (n : ℕ) (F : Finset Face) (m : ι → Face → T) (h : Face → V) :
    Compare (fun i j => ∏ f ∈ F, onsite w β (alphabet n) (m i f - m j f))
      (fun i => ∑ f ∈ F, -dot (h f) (lat (m i f)))
      (3/2 * exp (-(β*w₀)/2) * ∑ f ∈ F, sq (h f)) := by
  induction F using Finset.induction_on with
  | empty => simp; exact start
  | @insert f F hf ih =>
    have hh := ih.site hw hb ht n (fun i => m i f) (h f)
    simp only [Finset.prod_insert hf,Finset.sum_insert hf,mul_add]
    convert hh using 1
    · funext i j; ring
    · funext i; simp [add_comm]
    · ring

theorem joint_site_bound (Λ : Region) (hw : admissibleCore w₀ w) (hb : 0 < β)
    (ht : siteThreshold ≤ β*w₀) (s : Edge → ℝ) (h : Face → V) :
    exp (-(3/2 * exp (-(β*w₀)/2) * (∑ f ∈ faces Λ, sq (h f)) + extensionCost Λ s / (2*β))) ≤
      gibbs Λ w β (fun z => cos (jointObs Λ s h z)) :=
  sample_core_comparison hw hb s h _ fun n _ p =>
    site_comparison hw hb ht n (faces Λ) (fun i => charge (p i)) h

end Orientation.Joint

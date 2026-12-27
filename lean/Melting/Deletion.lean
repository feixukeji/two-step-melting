import Melting.Rooted

/-! A direct finite-volume deletion bound for real activities. -/
noncomputable section
open Finset Real
namespace Melting.Tree.Polymer
open scoped Classical
set_option linter.unusedSectionVars false

variable {P X : Type} [DecidableEq X] [DecidableEq P] (A : Polymer P X) (w : P → ℝ)

def compatible (S : Finset P) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (A.sites i) (A.sites j)
def term (S : Finset P) := if A.compatible S then ∏ i ∈ S, w i else 0
def Z (D : Finset P) := ∑ S ∈ D.powerset, A.term w S
def away (D : Finset P) (i : P) := D.filter fun j => Disjoint (A.sites i) (A.sites j)

lemma compat_insert (S : Finset P) (i : P) (hi : i ∉ S) :
    A.compatible (insert i S) ↔ A.compatible S ∧ ∀ j ∈ S, Disjoint (A.sites i) (A.sites j) := by
  constructor
  · intro h
    exact ⟨fun j hj k hk => h j (mem_insert_of_mem hj) k (mem_insert_of_mem hk),
      fun j hj => h i (mem_insert_self _ _) j (mem_insert_of_mem hj)
        (fun he => hi (he.symm ▸ hj))⟩
  · rintro ⟨hc,ht⟩ j hj k hk hne
    rcases mem_insert.mp hj with hj₁|hj₁
    · subst j
      exact ht k ((mem_insert.mp hk).resolve_left (Ne.symm hne))
    rcases mem_insert.mp hk with hk₁|hk₁
    · subst k; exact (ht j hj₁).symm
    exact hc j hj₁ k hk₁ hne

lemma Z_insert (D : Finset P) (i : P) (hi : i ∉ D) :
    A.Z w (insert i D) = A.Z w D + w i * A.Z w (A.away D i) := by
  have hset : (A.away D i).powerset = D.powerset.filter
      (fun S => ∀ j ∈ S, Disjoint (A.sites i) (A.sites j)) := by
    ext S
    simp only [away,mem_powerset,mem_filter,subset_iff]
    constructor
    · intro h; exact ⟨fun j hj => (h hj).1,fun j hj => (h hj).2⟩
    · exact fun h j hj => ⟨h.1 hj,h.2 j hj⟩
  unfold Z
  rw [sum_powerset_insert hi,hset,sum_filter,mul_sum]
  congr 1
  apply sum_congr rfl
  intro S hS
  have h := notMem_mono (mem_powerset.mp hS) hi
  unfold term
  rw [compat_insert A S i h,prod_insert h]
  split_ifs <;> simp_all

@[simp] lemma Z_empty : A.Z w ∅ = 1 := by simp [Z,term,compatible]

private lemma ratio {a b v : ℝ} (hb : 0 < b) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (h : |a-b| ≤ v/2*b) :
    0 < a ∧ |log a - log b| ≤ v := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have ha : 0 < a := by nlinarith
  refine ⟨ha,abs_le.mpr ⟨?_,?_⟩⟩
  · have he : b ≤ exp v * a := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp v) ha.le)
      have hm := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ v+1 by positivity)
      have ht := mul_nonneg (mul_nonneg hv (sub_nonneg.mpr hv')) hb.le
      linarith only [hm,ht]
    have hl := log_le_log hb he
    rw [log_mul (exp_pos _).ne' ha.ne',log_exp] at hl; linarith
  · have he : a ≤ exp v * b := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp v) hb.le)
      nlinarith
    have hl := log_le_log ha he
    rw [log_mul (exp_pos _).ne' hb.ne',log_exp] at hl; linarith

variable {A w} {ρ : ℝ}

lemma small_vertex {D : Finset P} (h : A.Small D ρ) {i} (hi : i ∈ D)
    (hs : (A.sites i).Nonempty) : A.budget 8 i ≤ 1 := by
  obtain ⟨x,hx⟩ := hs
  exact (single_le_sum (f := A.budget 8) (fun _ _ => A.budget_nonneg _ _)
    (show i ∈ A.atSite D x from mem_filter.mpr ⟨hi,hx⟩)).trans
      ((h.2.2 x).trans (h.2.1.trans (by norm_num)))

def stable (A : Polymer P X) (w : P → ℝ) (D : Finset P) :=
  0 < A.Z w D ∧ ∀ B ⊆ D, |log (A.Z w D) - log (A.Z w B)| ≤
    ∑ i ∈ D \ B, A.budget 8 i

lemma local_deletion (hw : ∀ i, |w i| ≤ A.bound i) (hs : ∀ i, (A.sites i).Nonempty)
    (D : Finset P) (i : P) (hi : i ∉ D) (h : A.Small (insert i D) ρ)
    (hd : A.stable w D) (hb : 0 < A.Z w (A.away D i)) :
    0 < A.Z w (insert i D) ∧
    |log (A.Z w (insert i D)) - log (A.Z w D)| ≤ A.budget 8 i := by
  apply ratio hd.1 (A.budget_nonneg _ _) (small_vertex h (mem_insert_self _ _) (hs i))
  have hl := hd.2 (A.away D i) (filter_subset _ _)
  have he : (∑ j ∈ D \ A.away D i, A.budget 8 j) ≤ (A.size i : ℝ) := by
    have ht := (h.subset (subset_insert i D)).sum_touch i (T := A.budget 8) (fun j => le_rfl)
    have eq : D \ A.away D i = D.filter (fun j => ¬Disjoint (A.sites i) (A.sites j)) := by
      ext j; simp [away]; tauto
    rw [eq,sum_filter]
    simp only [ite_not]
    have hc : ((A.sites i).card : ℝ) ≤ 2 * A.size i := by exact_mod_cast A.card i
    linarith only [ht,hc,mul_le_mul_of_nonneg_left h.2.1
      (Nat.cast_nonneg (α := ℝ) (A.sites i).card),Nat.cast_nonneg (α := ℝ) (A.size i)]
  have hlog : log (A.Z w (A.away D i)) ≤ (A.size i : ℝ) + log (A.Z w D) := by
    linarith [(abs_le.mp hl).1]
  have hZ := exp_le_exp.mpr hlog
  rw [exp_log hb,exp_add,exp_log hd.1] at hZ
  rw [Z_insert _ _ D i hi,add_sub_cancel_left,abs_mul,abs_of_pos hb]
  apply le_trans (mul_le_mul (hw i) hZ hb.le (A.nonneg i))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hd.1.le
  unfold budget
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (A.nonneg i)
  have h₁ : (1:ℝ) ≤ A.size i := by exact_mod_cast A.pos i
  have h₂ : (2:ℝ) ≤ exp (7*A.size i) := by linarith [add_one_le_exp (7*A.size i)]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply (mul_le_mul_of_nonneg_left h₂ (exp_nonneg _)).trans
  rw [← exp_add]; exact exp_le_exp.mpr (by linarith)

theorem deletion (hw : ∀ i, |w i| ≤ A.bound i) (hs : ∀ i, (A.sites i).Nonempty)
    (D : Finset P) (h : A.Small D ρ) : A.stable w D := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    have step (i) (hi : i ∈ D) : 0 < A.Z w D ∧
        |log (A.Z w D) - log (A.Z w (D.erase i))| ≤ A.budget 8 i := by
      have he := erase_ssubset hi
      have ht := (filter_subset (fun j => Disjoint (A.sites i) (A.sites j)) (D.erase i)).trans_ssubset he
      have hh := local_deletion hw hs (D.erase i) i (notMem_erase _ _) (by rwa [insert_erase hi])
        (ih _ he (h.subset he.1)) (ih _ ht (h.subset ht.1)).1
      rwa [insert_erase hi] at hh
    constructor
    · rcases D.eq_empty_or_nonempty with rfl|⟨i,hi⟩
      · simp
      · exact (step i hi).1
    · intro B hB
      by_cases he : B = D
      · simp [he]
      obtain ⟨i,hi,hn⟩ := exists_of_ssubset (show B ⊂ D from
        ⟨hB,fun hh => he (Subset.antisymm hB hh)⟩)
      have ht := erase_ssubset hi
      have hb := (ih _ ht (h.subset ht.1)).2 B (subset_erase.mpr ⟨hB,hn⟩)
      have heq : D \ B = insert i (D.erase i \ B) := by
        ext j; by_cases hji : j = i <;> simp [hji,hi,hn]
      rw [heq,sum_insert (by simp)]
      exact (abs_sub_le _ (log (A.Z w (D.erase i))) _).trans
        (add_le_add (step i hi).2 hb)

theorem delete_sites (hw : ∀ i, |w i| ≤ A.bound i) (hs : ∀ i, (A.sites i).Nonempty)
    (D : Finset P) (h : A.Small D ρ) (S : Finset X) :
    let B := D.filter fun i => Disjoint S (A.sites i)
    0 < A.Z w D ∧ 0 < A.Z w B ∧ |log (A.Z w D) - log (A.Z w B)| ≤ S.card * ρ := by
  intro B
  have hb : B ⊆ D := filter_subset _ _
  have hd := deletion hw hs D h
  refine ⟨hd.1,(deletion hw hs B (h.subset hb)).1,(hd.2 B hb).trans ?_⟩
  have he : D \ B = D.filter (fun i => ¬ Disjoint S (A.sites i)) := by
    ext i; simp [B]; tauto
  rw [he,sum_filter]
  calc
    _ ≤ ∑ j ∈ D, ∑ x ∈ S, if x ∈ A.sites j then A.budget 8 j else 0 := by
      apply sum_le_sum
      intro j _
      have hn (x : X) (_ : x ∈ S) :
          0 ≤ if x ∈ A.sites j then A.budget 8 j else 0 := by
        split; exact A.budget_nonneg _ _; exact le_rfl
      split
      next hd =>
        obtain ⟨x,hx,hj⟩ := not_disjoint_iff.mp hd
        simpa only [ite_eq_left hj] using single_le_sum hn hx
      · exact sum_nonneg hn
    _ = ∑ x ∈ S, ∑ j ∈ A.atSite D x, A.budget 8 j := by
      rw [sum_comm]; simp only [atSite,sum_filter]
    _ ≤ ∑ _ ∈ S, ρ := sum_le_sum fun x _ => h.2.2 x
    _ = _ := by simp

end Melting.Tree.Polymer

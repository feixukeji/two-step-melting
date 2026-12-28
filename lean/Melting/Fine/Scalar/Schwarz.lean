import Melting.Fine.Scalar.Cluster
import Mathlib.Analysis.Complex.Schwarz

/-! A separate Schwarz estimate at each edge. It pays an inverse
radius for each edge in a Möbius coefficient, independently of the
size of the surrounding region. -/
noncomputable section
open Orientation Real Finset Metric
open scoped Classical
namespace Melting.Fine.Scalar.Gas
open Melting.Fine.Upper (Connected SetE)

variable {S A : SetE} {L M : ℝ} {w : SetE → ℂ}

def Sparse (w : SetE → ℂ) (S : SetE) (L : ℝ) : Prop :=
  w ∅ = 1 ∧ (∀ A ⊆ S, ∀ B ⊆ S, Far A B → w (A ∪ B) = w A * w B) ∧
    ∀ A ⊆ S, ‖w A‖ * L^A.card ≤ small ^ A.card

def tilt (w : SetE → ℂ) (z : Edge → ℂ) (D : SetE) := w D * ∏ i ∈ D, z i
def coefficient (w : SetE → ℂ) (S : SetE) := delta S (lg w)

lemma Sparse.good (h : Sparse w S L) {z : Edge → ℂ} (hz : ∀ i ∈ S, ‖z i‖ ≤ L) :
    Good (tilt w z) S := by
  refine ⟨by simp [tilt,h.1],?_,?_⟩
  · intro A ha B hb hf
    simp only [tilt,h.2.1 _ ha _ hb hf,prod_union hf.disjoint]; ring
  intro A ha
  rw [tilt,norm_mul,norm_prod]
  apply le_trans _ (h.2.2 A ha)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [prod_const] using
    prod_le_prod₀ (s := A) (fun i _ => norm_nonneg (z i)) (fun i hi => hz i (ha hi))

lemma Sparse.main (h : Sparse w S L) (hL : 1 < L) : Good w S := by
  have ht := h.good (z := fun _ => 1) (fun _ _ => by simpa using hL.le)
  simpa [show tilt w (fun _ => 1) = w from by funext D; simp [tilt]] using ht

lemma inactive_series {e : Edge} (hw : ∀ D, e ∈ D → w D = 0) (A : SetE) :
    series w (insert e A) = series w A := by
  symm
  apply sum_subset (powerset_mono.mpr (subset_insert _ _))
  intro D hd hn
  apply hw
  by_contra he
  exact hn (mem_powerset.mpr fun i hi =>
    (mem_insert.mp (mem_powerset.mp hd hi)).resolve_left (fun h => he (h ▸ hi)))

lemma inactive_lg {e : Edge} (hw : ∀ D, e ∈ D → w D = 0) (A : SetE)
    (h : Good w (insert e A)) : lg w (insert e A) = lg w A := by
  by_cases he : e ∈ A
  · rw [insert_eq_of_mem he]
  rw [lg,sum_insert he,ratio,inactive_series hw,div_self
    (h.mono (pre_sub _ _)).ne,Complex.log_one,zero_add,lg]
  apply sum_congr rfl
  intro i _
  have hh : pre (insert e A) i =
      if idE e < idE i then insert e (pre A i) else pre A i := by
    simp only [pre,Melting.Upper.Prune.earlier,filter_insert]
  rw [ratio,hh]
  split
  · rw [insert_comm,inactive_series hw,inactive_series hw]; rfl
  · rfl

lemma coefficient_zero {e : Edge} (h : Good w S) (he : e ∈ S)
    (hw : ∀ D, e ∈ D → w D = 0) : coefficient w S = 0 :=
  delta_zero he fun D hd => inactive_lg hw D (h.mono (insert_subset he hd))

lemma lg_holo {U : Set ℂ} {a : ℂ → SetE → ℂ} (h : ∀ z ∈ U, Good (a z) S)
    (hh : ∀ D ⊆ S, DifferentiableOn ℂ (fun z => a z D) U) :
    DifferentiableOn ℂ (fun z => lg (a z) S) U := by
  have hs (D) (hd : D ⊆ S) : DifferentiableOn ℂ (fun z => series (a z) D) U :=
    DifferentiableOn.fun_sum fun i hi => hh _ ((mem_powerset.mp hi).trans hd)
  apply DifferentiableOn.fun_sum
  intro i hi
  have hp := pre_sub S i
  have he := insert_subset hi hp
  apply ((hs _ he).div (hs _ hp) fun z hz => ((h z hz).mono hp).ne).clog
  exact fun z hz => ((h z hz).mono he).slit (not_pre S i)

lemma coeff_holo {U : Set ℂ} {a : ℂ → SetE → ℂ} (h : ∀ z ∈ U, Good (a z) S)
    (hh : ∀ D ⊆ S, DifferentiableOn ℂ (fun z => a z D) U) :
    DifferentiableOn ℂ (fun z => coefficient (a z) S) U := by
  apply DifferentiableOn.fun_sum
  intro D hd
  have hd' := mem_powerset.mp hd
  exact (differentiableOn_const _).mul (lg_holo (fun z hz => (h z hz).mono hd')
    (fun i hi => hh i (hi.trans hd')))

lemma schwarz (hL : 1 < L) (f : (Edge → ℂ) → ℂ)
    (h : ∀ z, (∀ i ∈ S, ‖z i‖ ≤ L) → ‖f z‖ ≤ M)
    (hh : ∀ z, (∀ i ∈ S, ‖z i‖ ≤ L) → ∀ i ∈ S, DifferentiableOn ℂ
      (fun t => f (Function.update z i t)) (ball (0:ℂ) L))
    (hz : ∀ z, (∀ i ∈ S, ‖z i‖ ≤ L) → ∀ i ∈ S, z i = 0 → f z = 0)
    (A : SetE) (ha : A ⊆ S) (z : Edge → ℂ)
    (hb : ∀ i ∈ S, ‖z i‖ ≤ L) (ho : ∀ i ∈ A, z i = 1) :
    ‖f z‖ ≤ M / L^A.card := by
  induction A using Finset.induction_on generalizing z with
  | empty => simpa using h z hb
  | @insert i A hi ih =>
    obtain ⟨hiS,ha⟩ := insert_subset_iff.mp ha
    let g := fun t : ℂ => f (Function.update z i t)
    have ht (t : ℂ) (h : ‖t‖ ≤ L) : ∀ j ∈ S, ‖Function.update z i t j‖ ≤ L := by
      intro j hj
      by_cases he : j = i
      · simpa [he]
      · simpa [he] using hb j hj
    have hg : g 0 = 0 := hz _ (ht _ (by simp; linarith)) i hiS (by simp)
    have hm : Set.MapsTo g (ball 0 L) (closedBall (g 0) (M / L^A.card)) := by
      intro t h
      rw [hg,mem_closedBall_zero_iff]
      apply ih ha _ (ht _ (mem_ball_zero_iff.mp h).le)
      intro j hj
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
      exact ho _ (mem_insert_of_mem hj)
    have h₁ := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hh z hb _ hiS) hm
      (show (1:ℂ) ∈ ball 0 L by simpa)
    have he : g 1 = f z := by
      unfold g; rw [← ho i (mem_insert_self _ _),Function.update_eq_self]
    change dist (g 1) (g 0) ≤ _ at h₁
    rw [he,hg,dist_zero_right,dist_zero_right,norm_one,mul_one,div_div] at h₁
    rwa [card_insert_of_notMem hi,pow_succ]

theorem Sparse.coeff_bound (h : Sparse w S L) (hL : 1 < L) :
    ‖coefficient w S‖ ≤ (2:ℝ)^S.card * S.card / L^S.card := by
  let f := fun z => coefficient (tilt w z) S
  have hh (z) (hz : ∀ i ∈ S, ‖z i‖ ≤ L) (i : Edge) (_hi : i ∈ S) (a : ℂ) (ha : ‖a‖ ≤ L) :
      Good (tilt w (Function.update z i a)) S := by
    apply h.good
    intro j hj
    by_cases he : j = i
    · simpa [he]
    · simpa [he] using hz j hj
  have he : coefficient w S = f (fun _ => 1) := by
    unfold f
    rw [show tilt w (fun _ => 1) = w from by funext; simp [tilt]]
  rw [he]
  apply schwarz hL f _ _ _ _ (Subset.refl S) _ (fun _ _ => by simpa using hL.le) (fun _ _ => rfl)
  · intro z hz
    apply (norm_sum_le _ _).trans
    apply le_trans (b := ∑ _D ∈ S.powerset, (S.card:ℝ))
    · apply sum_le_sum
      intro D hd
      rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      exact ((h.good hz).mono (mem_powerset.mp hd)).norm_log.trans
        (by exact_mod_cast card_le_card (mem_powerset.mp hd))
    simp
  · intro z hz i hi
    apply coeff_holo (a := fun a => tilt w (Function.update z i a))
      (fun a ha => hh _ hz i hi a (mem_ball_zero_iff.mp ha).le)
    intro D _
    apply (differentiableOn_const _).mul
    apply DifferentiableOn.fun_finsetProd
    intro j _
    by_cases he : j = i <;> simp [he]; fun_prop
  · intro z hz i hi he
    apply coefficient_zero (h.good hz) hi
    exact fun D hd => by rw [tilt,prod_eq_zero hd he,mul_zero]

lemma disconnected (h : Good w S)
    (hr : ∀ D ⊆ S, (series w D).im = 0 ∧ 0 < (series w D).re) (hn : ¬ Connected S) :
    coefficient w S = 0 := by
  rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp [coefficient,delta,lg]
  obtain ⟨A,ha,hi'⟩ := Upper.piece_exists hi
  have hs : S \ A ≠ ∅ := fun hh => hn (by
    rw [← Subset.antisymm ha.2.1 (sdiff_eq_empty_iff_subset.mp hh)]
    exact ha.1)
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hs
  let f := fun D : SetE => (log (series w (D ∩ A)).re : ℂ)
  let g := fun D : SetE => (log (series w (D \ A)).re : ℂ)
  have he (D) (hd : D ⊆ S) : lg w D = f D + g D := by
    have h₁ : D ∩ A ⊆ S := inter_subset_left.trans hd
    have h₂ : D \ A ⊆ S := sdiff_subset.trans hd
    have hf : Far (D ∩ A) (D \ A) := fun i hi j hj =>
      rest_far ha i (mem_inter.mp hi).2 j (mem_sdiff.mpr
        ⟨hd (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2⟩)
    have hx := series_split h h₁ h₂ hf
    rw [show (D ∩ A) ∪ (D \ A) = D by ext x; simp; tauto] at hx
    rw [(h.mono hd).real (fun B hb => hr _ (hb.trans hd)),hx,Complex.mul_re,(hr _ h₁).1,
      zero_mul,sub_zero,log_mul (hr _ h₁).2.ne' (hr _ h₂).2.ne',Complex.ofReal_add]
  have hf : delta S f = 0 := by
    apply delta_zero (mem_sdiff.mp hj).1
    intro D _
    have ht : insert j D ∩ A = D ∩ A := by
      ext x; by_cases hx : x = j <;> simp [hx,(mem_sdiff.mp hj).2]
    simp [f,ht]
  have hg : delta S g = 0 := by
    apply delta_zero hi
    intro D _
    have ht : insert i D \ A = D \ A := by ext x; by_cases hx : x = i <;> simp [hx,hi']
    simp [g,ht]
  rw [coefficient,delta_congr (g := fun D => f D + g D) he,delta_add,hf,hg,add_zero]

end Melting.Fine.Scalar.Gas

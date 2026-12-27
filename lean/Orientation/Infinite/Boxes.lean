import Orientation.Infinite.Translate

/-! Box averages, boundary errors, and eventual clearance of any fixed interior point. -/
noncomputable section
open MeasureTheory Filter Topology
namespace Orientation.Infinite

abbrev D (n : ℕ) := box 0 n
abbrev vol (n : ℕ) := ((D n).card : ℝ)
lemma vol_pos (n : ℕ) : 0 < vol n := by
  exact_mod_cast Finset.card_pos.mpr (show (D n).Nonempty from ⟨0,center_mem _ _⟩)

def meanBox (n : ℕ) (f : T → ℝ) := (∑ z ∈ D n, f z) / vol n

lemma mean_const (n : ℕ) (c : ℝ) : meanBox n (fun _ => c) = c := by
  simp only [meanBox,Finset.sum_const,nsmul_eq_mul]
  exact mul_div_cancel_left₀ c (vol_pos n).ne'

lemma mean_mono {n : ℕ} {f g : T → ℝ} (h : ∀ z ∈ D n, f z ≤ g z) :
    meanBox n f ≤ meanBox n g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (vol_pos n).le

lemma mean_congr {n : ℕ} {f g : T → ℝ} (h : ∀ z ∈ D n, f z = g z) :
    meanBox n f = meanBox n g := by rw [meanBox,meanBox,Finset.sum_congr rfl h]

lemma box_in {r : T} {m : ℕ} (hr : r ∈ D m) (n : ℕ) : box r n ⊆ D (n+m) := by
  intro x hx
  simp [D,box] at hr hx ⊢
  omega

lemma eventual_box (x : T) : ∀ᶠ n : ℕ in atTop, x ∈ D n := by
  filter_upwards [eventually_ge_atTop (x.1.natAbs+x.2.natAbs)] with n hn
  simp [D,box]; omega

lemma bulk_subset (Λ : Region) : ∀ᶠ n : ℕ in atTop, ∀ z ∈ D n, Λ ⊆ box z (2*n) := by
  filter_upwards [(eventually_all_finset Λ).mpr (fun x _ => eventual_box x)] with n hn
  intro z hz x hx
  have h := hn x hx
  simp [D,box] at h hz ⊢
  omega

lemma bulk_clear (x : T) (r : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ D n, clearance (box z (2*n)) x r := by
  filter_upwards [bulk_subset (box x ⌈r⌉₊)] with n hn
  exact fun z hz y hy => (Nat.le_ceil r).trans (box_out _ _ _ (mt (@hn z hz y) hy))

lemma vol_ratio (m : ℕ) :
    Tendsto (fun n => (vol (n+m)-vol n)/vol n) atTop (𝓝 0) := by
  have h := ((tendsto_add_mul_div_add_mul_atTop_nhds (4*m+1:ℝ) 1 4 (d := 4)
    (by norm_num)).pow 2).sub_const 1
  norm_num at h
  refine h.congr fun n => ?_
  have hn := vol_pos n
  rw [sub_div,div_self hn.ne']
  simp only [vol,D,box_card,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  rw [div_pow]
  ring_nf

lemma fringe {n m : ℕ} {r : T} (hr : r ∈ D m) (f : T → ℝ) {R : ℝ} (hR : ∀ x, |f x| ≤ R) :
    |(∑ z ∈ D (n+m), f z) - ∑ z ∈ box r n, f z| ≤ (vol (n+m)-vol n)*R := by
  have hs := box_in hr n
  rw [← Finset.sum_sdiff hs,add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun z _ => hR z)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset hs,
    Nat.cast_sub (Finset.card_le_card hs)]
  simp only [D,vol,box_card,le_refl]

lemma mean_move (f : ℕ → T → ℝ) {R : ℝ} (hR : ∀ n z, |f n z| ≤ R) (r : T) :
    Tendsto (fun n => meanBox n (fun z => f n (z+r)) - meanBox n (f n)) atTop (𝓝 0) := by
  obtain ⟨m,hm⟩ := (eventual_box r).exists
  have hl := (vol_ratio m).mul_const (2*R)
  rw [zero_mul] at hl
  apply squeeze_zero_norm _ hl
  intro n
  have h : ∑ z ∈ D n, f n (z+r) = ∑ z ∈ box r n, f n z := by
    have ht : Translates (D n) (box r n) r := by simpa using trans_box 0 r n
    rw [← Finset.sum_attach,← Finset.sum_attach (box r n)]
    exact (siteEquiv ht).sum_comp (fun i => f n i)
  dsimp only [meanBox]
  rw [h,← sub_div,Real.norm_eq_abs,abs_div,abs_of_pos (vol_pos n),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (vol_pos n).le
  have h₁ := abs_le.mp (fringe (n := n) hm (f n) (hR n))
  have h₂ := abs_le.mp (fringe (n := n) (center_mem 0 m) (f n) (hR n))
  rw [abs_le]
  unfold D at *
  constructor <;> linarith

end Orientation.Infinite

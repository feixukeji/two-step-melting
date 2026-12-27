import Melting.Lower.Airy

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

open Orientation.Joint (fieldOf stressOf Jet potentialOf corners jetBound stress_bound jetBound_pos)

abbrev Slot (Λ : Region) := ↥(edges Λ) ⊕ (↥(faces Λ) ⊕ ↥(faces Λ))
def pack (Λ : Region) (T : Edge → ℝ) (G : Face → V) : Slot Λ → ℝ :=
  Sum.elim (fun e => T e) (Sum.elim (fun f => (G f).1) (fun f => (G f).2))

lemma pack_dot (Λ : Region) (T S : Edge → ℝ) (G H : Face → V) :
    ∑ i, pack Λ T G i * pack Λ S H i =
    (∑ e ∈ edges Λ, T e * S e) + ∑ f ∈ faces Λ, dot (G f) (H f) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,← sum_attach (edges Λ),← sum_attach (faces Λ)]
  simp [pack,univ_eq_attach,dot,sum_add_distrib]

variable [d₀ : Regime] {Λ : Region}
def rows (Λ : Region) (β K : ℝ) (z : Config) : Slot Λ → ℝ :=
  pack Λ (fun e => √β * P (B z.1) e) (fun f => √(2*K) • included (fun g => lat (Q z g)) f)

def source (Λ : Region) (β K : ℝ) (T : Edge → ℝ) (G : Face → V) : Slot Λ → ℝ :=
  pack Λ (fun e => T e / √β) (fun f => (√(2*K))⁻¹ • included G f)

variable {β K L : ℝ}
lemma source_dot (hb : 0 < β) (hk : 0 < K) (T : Edge → ℝ) (G : Face → V) (z : Config) :
    ∑ i, source Λ β K T G i * rows Λ β K z i =
    (∑ e ∈ edges Λ, T e * P (B z.1) e) +
    ∑ f ∈ faces Λ, dot (included G f) (lat (Q z f)) := by
  rw [source,rows,pack_dot]
  congr 1
  · exact sum_congr rfl fun e _ => by field_simp
  · apply sum_congr rfl
    intro f _
    have h : (√(2*K):ℝ) ≠ 0 := by positivity
    cases hm : d₀.scalar <;> simp [included,hm,dot]; field_simp

lemma source_sq (hb : 0 < β) (hk : 0 < K) (T : Edge → ℝ) (G : Face → V) :
    ∑ i, source Λ β K T G i ^ 2 =
    (∑ e ∈ edges Λ, T e ^ 2) / β +
      (∑ f ∈ faces Λ, Orientation.sq (included G f)) / (2*K) := by
  simp only [pow_two,source,pack_dot]
  rw [sum_div,sum_div]
  congr 1
  · apply sum_congr rfl
    intro e _
    rw [← pow_two,div_pow,sq_sqrt hb.le,pow_two]
  · apply sum_congr rfl
    intro f _
    simp only [Orientation.sq,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    simp only [← pow_two,mul_pow,inv_pow,sq_sqrt (by positivity : 0 ≤ 2*K)]
    ring

lemma Regular.field {w : Jet} {H : ℝ} {f : Face} (h : Regular f.1 2 w H) :
    Orientation.sq (included (fieldOf w) f) ≤ 10 * H^2 := by
  by_cases hm : d₀.scalar = true
  · have he (x y : T) (hx : dist x f.1 ≤ 1) (hy : dist y f.1 ≤ 1)
        (hd : dist y x = 1) : |potentialOf w y - potentialOf w x| ≤ H := by
      exact (h.diff hm x y (hx.trans (by norm_num)) (hy.trans (by norm_num))).trans
        (by rw [hd,mul_one])
    have hc (r s : ℝ) (hr : |r| ≤ H) (hs : |s| ≤ H) :
        Orientation.sq (J (planeGrad r s)) ≤ 10 * H^2 := by
      have hp := (abs_nonneg _).trans hr
      have hh : |(2*s-r)/√3| ≤ 3*H := by
        rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < √3),div_le_iff₀ (by positivity)]
        apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_sqrt.mpr (by norm_num)))
        rw [abs_le]; constructor <;> linarith [abs_le.mp hr,abs_le.mp hs]
      simp only [Orientation.sq,dot,J,planeGrad,← pow_two]
      have h₁ := pow_le_pow_left₀ (abs_nonneg _) hh 2
      have h₂ := pow_le_pow_left₀ (abs_nonneg _) hr 2
      rw [sq_abs] at h₁ h₂
      linarith
    obtain ⟨h₁,h₂,h₃⟩ := corners f.1
    rw [included,ite_eq_left hm,fieldOf,airyField,affineGrad]
    split
    · exact hc _ _ (he _ _ (by simp) h₁ (by norm_num [dist_eq_norm,a,Prod.norm_def]))
        (he _ _ (by simp) h₂ (by norm_num [dist_eq_norm,b,Prod.norm_def]))
    · exact hc _ _ (he _ _ h₂ h₃ (by norm_num [dist_eq_norm,a,Prod.norm_def]))
        (he _ _ h₁ h₃ (by norm_num [dist_eq_norm,b,Prod.norm_def]))
  · simp [included,hm]; positivity

def marker (f : Face) : Edge := (f.1,if f.2 then 0 else 1)
omit d₀ in
lemma marker_inj : Function.Injective marker := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  cases i <;> cases j <;> simp_all [marker]

def stressRow (Λ : Region) (β K : ℝ) (w : Jet) :=
  source Λ β K (-stressOf w) (-fieldOf w)

lemma test_eval (hb : 0 < β) (hk : 0 < K) (w : Jet) (z : Config)
    (hx : ∀ e, e ∉ edges Λ → B z.1 e = 0) (hs : ∀ e, e ∉ edges Λ → z.2 e = 0) :
    ∑ i, stressRow Λ β K w i * rows Λ β K z i = probe (faces Λ) (reading w) (charge z) := by
  rw [stressRow,source_dot hb hk,read_test w z hx hs,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro f _
  cases hm : d₀.scalar <;> simp [included,hm,dot]; ring

def stressCost := 3010 * jetBound
omit d₀ in
lemma stressCost_pos : 0 < stressCost := mul_pos (by norm_num) jetBound_pos

variable {B' : Finset Block} {k : ℕ}
lemma Tests.cost (A : Tests (faces Λ) B' k) (hb : 0 < β) (hL : 0 < L)
    (hβ : L ≤ β * unitScale^2) (hk : L ≤ K) (i : Index k B') :
    ∑ e, stressRow Λ β K (A.w i) e ^ 2 ≤ stressCost / L := by
  obtain ⟨g,hg,hd⟩ := A.bound i
  have hu := unit_pos
  have ht : 0 < K := hL.trans_le hk
  have h₁ : (∑ e ∈ edges Λ, (-stressOf (A.w i)) e ^ 2) ≤ 3000*jetBound / unitScale^2 := by
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 3000))
    rw [sum_mul,mul_sum]
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂ := A.D i))
      (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    rw [← sum_subset (subset_union_right (s₁ := edges Λ) (s₂ := A.D i)) (f := fun e =>
      (-stressOf (A.w i)) e ^ 2 * unitScale^2) (fun e _ he => by
        simp [show stressOf (A.w i) e = 0 from by_contra fun h => A.supp i e he (.inl h)])]
    apply sum_le_sum
    intro e he
    simp only [Pi.neg_apply,neg_sq]
    have h := stress_bound (hg e he).smooth
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)] at h
    exact h
  have h₂ : (∑ f ∈ faces Λ, Orientation.sq (included (-fieldOf (A.w i)) f)) ≤
      10 * jetBound := by
    let S := (faces Λ).filter fun f => marker f ∈ A.D i
    rw [← sum_subset (show S ⊆ faces Λ from filter_subset _ _) (fun f hf he => by
      have hn : marker f ∉ A.D i := fun h => he (mem_filter.mpr ⟨hf,h⟩)
      by_cases h : d₀.scalar = true
      · have hz : fieldOf (A.w i) f = 0 := by_contra fun ht =>
          A.supp i _ hn (.inr ⟨h,f.2,ht⟩)
        simp [included,h,hz]
      · simp [included,h])]
    apply le_trans _ (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 10))
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show S.image marker ⊆ A.D i from image_subset_iff.mpr fun f hf => (mem_filter.mp hf).2)
      (fun _ _ _ => by positivity))
    rw [sum_image marker_inj.injOn]
    apply sum_le_sum
    intro f hf
    have h := Regular.field (f := f) (hg (marker f) (mem_filter.mp hf).2)
    cases hm : d₀.scalar <;> simpa [included,hm,Orientation.sq,dot] using h
  rw [stressRow,source_sq hb ht,stressCost,show 3010*jetBound = 3000*jetBound + 10*jetBound by ring,add_div]
  apply add_le_add
  · apply (div_le_div_of_nonneg_right h₁ hb.le).trans
    rw [div_div, mul_comm (unitScale^2)]
    exact div_le_div_of_nonneg_left (by have := jetBound_pos; positivity) hL hβ
  · exact (div_le_div_of_nonneg_right h₂ (by positivity : 0 ≤ 2*K)).trans
      (div_le_div_of_nonneg_left (by have := jetBound_pos; positivity) hL (by linarith))
end Melting.Lower

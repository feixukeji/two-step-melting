import Melting.Statement
import Orientation.Green

noncomputable section
open Orientation Real
namespace Melting

variable {δ w E : ℝ} {F : Corr}

lemma arbitrarily_far (δ l : ℝ) : ∃ Λ x y, Bulk δ Λ x y ∧ l ≤ radius x y := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max l 1)
  have hl := (le_max_left l 1).trans hn.le
  have h₁ := (le_max_right l 1).trans hn.le
  let x : T := (n,0)
  have hr : radius x 0 = n := by
    simp [radius, x, lattice_square, Real.sqrt_sq]
  obtain ⟨m,hm⟩ := exists_nat_gt ((n:ℝ) + 2 * |δ * radius x 0|)
  let Λ := (Finset.Icc (-(m:ℤ)) m) ×ˢ (Finset.Icc (-(m:ℤ)) m)
  have mem (i j : ℤ) : (i,j) ∈ Λ ↔ -(m:ℤ) ≤ i ∧ i ≤ m ∧ -(m:ℤ) ≤ j ∧ j ≤ m := by
    simp [Λ,and_assoc]
  have hΛ : IsBox Λ := ⟨⟨(0,0),(mem _ _).mpr (by omega)⟩,_,_,_,_,mem⟩
  have cl (y : T) (hy : |(y.1 : ℝ)| ≤ n) (hz : |(y.2 : ℝ)| ≤ n) :
      clearance Λ y (δ * radius x 0) := by
    rintro ⟨i,j⟩ hij
    by_contra! h
    obtain ⟨h₂,h₃⟩ := coord_bound y (i,j)
    simp only [abs_le] at h₂ h₃ hy hz
    have ha := le_abs_self (δ * radius x 0)
    apply hij
    rw [mem]
    exact_mod_cast (show -(m:ℝ) ≤ i ∧ (i:ℝ) ≤ m ∧ -(m:ℝ) ≤ j ∧ (j:ℝ) ≤ m from
      ⟨by linarith,by linarith,by linarith,by linarith⟩)
  exact ⟨Λ,x,0,⟨hΛ,by rwa [hr],cl x (by simp [x]) (by simp [x]),
    cl 0 (by simp) (by simp)⟩,by rwa [hr]⟩

lemma tail_pos_iff : 0 < tailInf δ F ↔ ∃ t : ℝ, 0 < t ∧ TailBound δ F t := by
  unfold tailInf
  rw [lt_iSup_iff]
  constructor
  · rintro ⟨⟨t,ht⟩,hp⟩
    exact ⟨t,by simpa using hp,ht⟩
  · rintro ⟨t,hp,ht⟩
    exact ⟨⟨t,ht⟩,by simpa using hp⟩

lemma exp_rate (hu : ExpUpper (Bulk δ) F)
    (hp : ∀ Λ, IsBox Λ → ∀ x y, 0 < F Λ x y) : 0 < m δ F := by
  obtain ⟨C,t,hC,ht,h⟩ := hu
  refine tail_pos_iff.mpr ⟨t/2,by positivity,log C / (t/2),fun Λ x y hxy hl => ?_⟩
  have hr : 0 < radius x y := lt_of_lt_of_le zero_lt_one hxy.2.1
  have hh := log_le_log (hp Λ hxy.1 x y) (h Λ x y hxy)
  rw [log_mul hC.ne' (exp_pos _).ne',log_exp] at hh
  exact (le_div_iff₀ hr).mpr (by linarith [(div_le_iff₀ (by positivity)).mp hl])

lemma no_rate (hl : PowLower (Bulk δ) F) : ¬ 0 < m δ F := by
  obtain ⟨c,t,hc,ht,h⟩ := hl
  intro hm
  obtain ⟨a,ha,l,hh⟩ := tail_pos_iff.mp hm
  let d := a / (2*t)
  have hd : 0 < d := by unfold d; positivity
  have hdt : 2*t*d = a := by unfold d; field_simp
  let K := t*(2*d-1-log d) - log c
  obtain ⟨Λ,x,y,hxy,hR⟩ := arbitrarily_far δ (max l ((K+1)/(a/2)))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hR
  have hr : 0 < radius x y := lt_of_lt_of_le zero_lt_one hxy.2.1
  have ht' := (le_div_iff₀ hr).mp (hh Λ x y hxy h₁)
  have hlog := log_le_log (by positivity) (h Λ x y hxy)
  rw [log_mul hc.ne' (by positivity), log_rpow (by positivity)] at hlog
  have hs := log_le_sub_one_of_pos (show 0 < d * (2+radius x y) by positivity)
  rw [log_mul hd.ne' (by positivity)] at hs
  have hk := (div_le_iff₀ (by positivity)).mp h₂
  unfold K at hk
  linarith only [ht',hk,hlog,mul_le_mul_of_nonneg_left hs ht.le,
    congrArg (fun z => z * radius x y) hdt]

lemma no_order (hu : PowUpper (Bulk δ) F) : ¬ 0 < tailInf δ F := by
  obtain ⟨C,t,hC,ht,h⟩ := hu
  intro ho
  obtain ⟨a,ha,l,hh⟩ := tail_pos_iff.mp ho
  obtain ⟨Λ,x,y,hxy,hR⟩ := arbitrarily_far δ (max l (exp ((log C - log a)/t)))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hR
  have hr : 0 < radius x y := lt_of_lt_of_le zero_lt_one hxy.2.1
  have hs := log_le_log ha ((hh Λ x y hxy h₁).trans (h Λ x y hxy))
  rw [log_mul hC.ne' (by positivity),log_rpow (by positivity)] at hs
  have hh' := log_lt_log (exp_pos _) (show exp ((log C - log a)/t) < 2 + radius x y by linarith)
  rw [log_exp] at hh'
  linarith [(div_lt_iff₀ ht).mp hh']

lemma boundaries {h u s : ℝ} (hh : 0 < h) (hu : h < u) (hs : 2*u < s)
    (hm : PositiveMono (Gθ w E))
    (hli : ∀ β, 0 < β → β < h → ExpUpper (Bulk δ) (Gθ w E β))
    (hhe : ∀ β, u < β → β < 2*u → Power (Bulk δ) (Gθ w E β))
    (hso : ∀ β, s < β → Ordered (Bulk δ) (Gθ w E β)) :
    h ≤ βliq δ w E ∧ βliq δ w E ≤ u ∧ 2*u ≤ βord δ w E ∧ βord δ w E ≤ s := by
  let A := {β : ℝ | 0 < β ∧ 0 < m δ (Gθ w E β)}
  let D := {β : ℝ | 0 < β ∧ 0 < o δ w E β}
  have li (β : ℝ) (hb : 0 < β) (he : β < h) : β ∈ A :=
    ⟨hb,exp_rate (hli β hb he) fun Λ hΛ x y => (hm Λ hΛ x y).1 β hb⟩
  have so (β : ℝ) (hb : s < β) : β ∈ D :=
    ⟨by linarith,tail_pos_iff.mpr ⟨1/2,by norm_num,0,fun Λ x y hxy _ => hso β hb Λ x y hxy⟩⟩
  have ub : u ∈ upperBounds A := by
    rintro β ⟨hb,hr⟩
    by_contra! hβ
    obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hβ (show u < 2*u by linarith))
    obtain ⟨htβ,htu⟩ := lt_min_iff.mp ht'
    obtain ⟨c,_,_,a,hc,_,ha,hb',he⟩ := hhe t ht htu
    apply no_rate _ hr
    refine ⟨c,a,hc,ha.trans_le hb',fun Λ x y hxy => (he Λ x y hxy).1.trans ?_⟩
    exact (hm Λ hxy.1 x y).2 (show 0 < t by linarith) hb htβ.le
  have lb : 2*u ∈ lowerBounds D := by
    rintro β ⟨hb,hr⟩
    by_contra! hβ
    obtain ⟨t,ht,ht'⟩ := exists_between (max_lt hβ (show u < 2*u by linarith))
    obtain ⟨htβ,htu⟩ := max_lt_iff.mp ht
    obtain ⟨_,C,a,_,_,hC,ha,_,he⟩ := hhe t htu ht'
    apply no_order _ hr
    exact ⟨C,a,hC,ha,fun Λ x y hxy =>
      ((hm Λ hxy.1 x y).2 hb (show 0 < t by linarith) htβ.le).trans (he Λ x y hxy).2⟩
  have hA : A.Nonempty := ⟨h/2,li _ (by linarith) (by linarith)⟩
  have hD : D.Nonempty := ⟨s+1,so _ (by linarith)⟩
  change h ≤ sSup A ∧ sSup A ≤ u ∧ 2*u ≤ sInf D ∧ sInf D ≤ s
  refine ⟨?_,csSup_le hA ub,le_csInf hD lb,?_⟩
  · by_contra! hlt
    obtain ⟨t,ht,ht'⟩ := exists_between (max_lt hlt hh)
    exact (max_lt_iff.mp ht).1.not_ge
      (le_csSup (show BddAbove A from ⟨u,ub⟩) (li t (max_lt_iff.mp ht).2 ht'))
  · by_contra! hlt
    obtain ⟨t,ht,ht'⟩ := exists_between hlt
    exact ht'.not_ge (csInf_le (show BddBelow D from ⟨_,lb⟩) (so t ht))

end Melting

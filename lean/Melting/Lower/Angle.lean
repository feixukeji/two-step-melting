import Melting.Lower.Solid

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

def angleF (x : T) (e : Edge) : V :=
  if e ∈ starEdges x then (p/6) • J (dir e) else 0
def angleL (x : T) (e : Edge) : ℝ :=
  if e ∈ starEdges x ∧ x = head e then p/6*√3 else 0

lemma angle_work {Λ : Region} (x : T) (X : Edge → V) (s : Edge → ℝ)
    (hx : ∀ e, e ∉ edges Λ → X e = 0) (hs : ∀ e, e ∉ edges Λ → s e = 0) :
    work Λ (angleF x) (angleL x) X s = p * angle X s x := by
  let g (e) := dot (angleF x e) (X e) + angleL x e * s e
  have he : work Λ (angleF x) (angleL x) X s = ∑ e ∈ starEdges x, g e := by
    apply Eq.trans (b := ∑ e ∈ edges Λ ∪ starEdges x, g e)
    · exact sum_subset subset_union_left fun e _ h => by simp [hx e h,hs e h,dot]
    · exact (sum_subset subset_union_right fun e _ h => by simp [g,angleF,angleL,h,dot]).symm
  rw [he,angle,← mul_div_assoc,mul_sum,sum_div]
  apply sum_congr rfl
  intro e he
  simp only [g,angleF,angleL,he,↓reduceIte,true_and]
  by_cases hh : x = head e <;> simp [endpoint,hh,dot] <;> ring

lemma periodic_angle (x : T) : Periodic (angleF x) (angleL x) := by
  intro y
  rw [angle_work _ _ _ (fun e h => (change_support _ e h).1) (fun e h => (change_support _ e h).2),
    changeX,changeS,lift_angle,show angle 0 0 x = 0 by simp [angle,endpoint,dot]]
  refine ⟨if x = y then 1 else 0,?_⟩
  have h : (√3:ℝ) ≠ 0 := by positivity
  by_cases he : x = y <;> simp [atSite,he,p]

def angleCost : ℝ := 1440*p^2

lemma angleCost_pos : 0 < angleCost := by unfold angleCost p; positivity

lemma angleF_sq (x : T) (e : Edge) : Orientation.sq (angleF x e) ≤ p^2 := by
  have hh : Orientation.sq ((p/6) • J (dir e)) = (p/6)^2 * Orientation.sq (J (dir e)) :=
    by simp [Orientation.sq,dot]; ring
  unfold angleF
  split
  · rw [hh,dir_unit]; nlinarith [sq_nonneg p]
  · simpa using sq_nonneg p

lemma angleL_sq (x : T) (e : Edge) : angleL x e ^ 2 ≤ p^2 := by
  unfold angleL
  split
  · rw [mul_pow,sq_sqrt (by norm_num)]; nlinarith [sq_nonneg p]
  · simpa using sq_nonneg p

variable [d₀ : Regime] {Λ : Region} {n : ℕ} {t β w E : ℝ}

lemma spin_bound (hm : d₀.scalar = false) (hΛ : IsBox Λ) (hc : Cold n t w E β)
    (F : Edge → V) (L : Edge → ℝ) (hp : Periodic F L)
    (D : Finset Edge) (hD : D.card ≤ 12)
    (hf : ∀ e, e ∉ D → F e = 0) (hl : ∀ e, e ∉ D → L e = 0)
    (hF : ∀ e, Orientation.sq (F e) ≤ 4*p^2) (hL : ∀ e, L e ^ 2 ≤ 4*p^2) :
    exp (-((chargeCost t + 1/β)*angleCost)) ≤ expect Λ w E β (testing Λ F L) := by
  have hD' : (D.card:ℝ) ≤ 12 := by exact_mod_cast hD
  have bound (g : Edge → ℝ) (h : ∀ e, g e ≤ 4*p^2) : ∑ e ∈ D, g e ≤ 48*p^2 := by
    apply (sum_le_sum (fun i _ => h i)).trans
    rw [sum_const,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right hD' (sq_nonneg p)]
  obtain ⟨s,H,he,hb⟩ := split_test D F
  have ha (e) : F e = s e • dir e - dual (-H) e := by
    have hh : F e = cut D F e := by by_cases h : e ∈ D <;> simp [cut,h,hf]
    rw [hh,he,dual_eq,dual_eq,Pi.neg_apply,Pi.neg_apply]
    abel
  have hv (e) : dual (-H) e = -dual H e := by rw [dual_eq,dual_eq,Pi.neg_apply,Pi.neg_apply]; abel
  apply solid_bound hm hΛ hc ha hp (dual (-H)) (fun e => by
    rw [sub_self]; exact Orientation.Joint.reciprocal_zero)
  · intro S
    unfold angleCost
    linarith only [hb S,bound _ hF,sum_nonneg (s := S) (fun e _ => sq_nonneg' (dual H e)),
      sq_nonneg p]
  · intro S
    have hli : ∑ e ∈ S, L e ^ 2 ≤ 48*p^2 := by
      apply le_trans _ (bound _ hL)
      apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂ := D))
        (fun _ _ _ => sq_nonneg _))
      exact le_of_eq (sum_subset (f := fun e => L e ^ 2) subset_union_right (fun e _ h => by simp [hl e h])).symm
    have hn (e) : Orientation.sq (dual (-H) e) = Orientation.sq (dual H e) := by
      rw [hv]; simp [Orientation.sq,dot]
    simp only [edgeCost,hn,sum_add_distrib,angleCost]
    linarith only [hli,hb S,bound _ hF,sum_nonneg (s := S) (fun e _ => sq_nonneg (s e)),sq_nonneg p]

lemma solid_single (hm : d₀.scalar = false) (hΛ : IsBox Λ) (hc : Cold n t w E β)
    (x : T) : exp (-((chargeCost t + 1/β)*angleCost)) ≤ expect Λ w E β (single x) := by
  apply (spin_bound hm hΛ hc _ _ (periodic_angle x) (starEdges x) (by rw [star_size]; decide)
    (fun e h => by simp [angleF,h]) (fun e h => by simp [angleL,h])
    (fun e => (angleF_sq x e).trans (by linarith [sq_nonneg p]))
    (fun e => (angleL_sq x e).trans (by linarith [sq_nonneg p]))).trans_eq
  apply expect_congr
  intro y hy
  rw [testing,angle_work _ _ _ hy.2.2 (fun e h => by simp [hy.2.1 e h])]
  rfl

lemma solid_pair (hm : d₀.scalar = false) (hΛ : IsBox Λ) (hc : Cold n t w E β)
    (x y : T) : exp (-((chargeCost t + 1/β)*angleCost)) ≤ Gθ w E β Λ x y := by
  have hF (e) : Orientation.sq ((angleF x - angleF y) e) ≤ 4*p^2 := by
    have hx := angleF_sq x e
    have hy := angleF_sq y e
    simp only [Pi.sub_apply,Orientation.sq,dot,Prod.fst_sub,Prod.snd_sub] at hx hy ⊢
    nlinarith only [hx,hy,sq_nonneg ((angleF x e).1+(angleF y e).1),
      sq_nonneg ((angleF x e).2+(angleF y e).2)]
  have hL (e) : ((angleL x - angleL y) e)^2 ≤ 4*p^2 := by
    rw [Pi.sub_apply]
    nlinarith only [angleL_sq x e,angleL_sq y e,sq_nonneg (angleL x e+angleL y e)]
  apply (spin_bound hm hΛ hc _ _ ((periodic_angle x).sub (periodic_angle y))
    (starEdges x ∪ starEdges y) (by
      apply (card_union_le _ _).trans; rw [star_size,star_size])
    (fun e h => by simp only [mem_union,not_or] at h; simp [angleF,h])
    (fun e h => by simp only [mem_union,not_or] at h; simp [angleL,h]) hF hL).trans_eq
  apply expect_congr
  intro z hz
  rw [testing,work_sub,angle_work _ _ _ hz.2.2 (fun e h => by simp [hz.2.1 e h]),
    angle_work _ _ _ hz.2.2 (fun e h => by simp [hz.2.1 e h]),← mul_sub]
  rfl
end Melting.Lower

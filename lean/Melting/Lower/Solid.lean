import Melting.Lower.Balance

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

open Orientation.Joint (reciprocal_neg reciprocal_zero)

variable {Λ : Region} {w E β t : ℝ} {n : ℕ}
lemma expect_congr {f g : Config → ℝ} (he : ∀ z, Active Λ z → f z = g z) :
    expect Λ w E β f = expect Λ w E β g := by
  unfold expect
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x =>
    congrArg (_ * ·) (he _ (draw_active x)))

variable [d₀ : Regime] {F : Edge → V} {L s : Edge → ℝ} {H : Face → V}
def testing (Λ : Region) (F : Edge → V) (L : Edge → ℝ) (y : Config) :=
  cos (work Λ F L (B y.1) (fun e => y.2 e))

lemma solid_character (hm : d₀.scalar = false) (hb : 0 < β) (hw : 0 < w)
    (h : ∀ e, F e = s e • dir e - dual H e) {k : Face → ℝ}
    (hk : ∀ e, ∃ m : ℤ, second H k e = L e + m * (2*π))
    (y : Config) (hy : Active Λ y) :
    cos (observable Λ β (β*w) (source Λ β (β*w) s 0) H k y) = testing Λ F L y := by
  let k₀ := fun f => k f - dot (H f) (lat (R (base f)))
  have he : liftK H k₀ = k := by funext f; simp [k₀,liftK]
  have ht := work_identity H k₀ (B y.1) (fun e => y.2 e)
    hy.2.2 (fun e h => by simp [hy.2.1 e h])
  rw [he] at ht
  have hz : probe (faces Λ) (field H k) (charge y) =
      ∑ e ∈ edges Λ, (-dot (dual H e) (B y.1 e) + second H k e * y.2 e) := by
    rw [← ht]
    apply sum_congr rfl
    intro f _
    rw [localQ_eq,curl_cast,Q,lat_add,lat_zsmul]
    simp [field,charge,hm,k₀,c,dot]
    ring
  choose m he' using hk
  rw [testing,observable,hz,source_dot hb (mul_pos hb hw)]
  have hzero : (∑ f ∈ faces Λ, dot (included 0 f) (lat (Q y f))) = 0 := by simp [included,dot]
  rw [hzero,add_zero,← sum_add_distrib]
  have hh (e) : -dot (dual H e) (B y.1 e) + second H k e * y.2 e + s e * P (B y.1) e =
      (dot (F e) (B y.1 e) + L e * y.2 e) + ((m e * y.2 e:ℤ):ℝ)*(2*π) := by
    rw [he',h]; simp [dot,P]; ring
  simp_rw [hh]
  rw [sum_add_distrib,← sum_mul,← Int.cast_sum,cos_add_int_mul_two_pi]
  rfl

lemma solid_bound (hm : d₀.scalar = false) (hΛ : IsBox Λ) (hc : Cold n t w E β)
    (h : ∀ e, F e = s e • dir e - dual H e) (hp : Periodic F L)
    (U : Edge → V) (hu : ∀ e, reciprocal (dual H e - U e))
    (M : ℝ) (hS : ∀ S : Finset Edge, ∑ e ∈ S, s e ^ 2 ≤ M)
    (hU : ∀ S : Finset Edge, ∑ e ∈ S, edgeCost U L e ≤ M) :
    exp (-((chargeCost t + 1/β)*M)) ≤ expect Λ w E β (testing Λ F L) := by
  obtain ⟨k,hk⟩ := face_lift h hp
  let A : Modular H k M := ⟨U,L,hu,hk,by simp [hm],hU⟩
  have hb := hc.positive
  apply le_trans _ ((cf hΛ hc (source Λ β (β*w) s 0) A).trans_eq
    (expect_congr (solid_character hm hb hc.slip h hk)))
  rw [source_sq hb (mul_pos hb hc.slip)]
  simp only [included,hm,Bool.false_eq_true,↓reduceIte,show Orientation.sq 0 = 0 by simp,
    sum_const_zero,zero_div,add_zero]
  rw [exp_le_exp,neg_le_neg_iff,add_mul,one_div,inv_mul_eq_div]
  exact add_le_add_right (div_le_div_of_nonneg_right (hS _) hb.le) _

omit d₀ in
lemma reciprocal_periodic (hr : ∀ e, reciprocal (F e)) : Periodic F 0 := by
  intro x
  choose m hm using fun e => reciprocal_integer (hr e)
  let a := fun e => if tail e = x then m e (R (head e - tail e)) else 0
  refine ⟨∑ e ∈ edges {x}, a e,?_⟩
  rw [Int.cast_sum,sum_mul]
  apply sum_congr rfl
  intro e _
  by_cases he : tail e = x
  · simpa [changeX,liftX,atSite,he,a] using hm e (R (head e - tail e))
  · simp [changeX,liftX,atSite,he,a,dot]

lemma solid_position (hm : d₀.scalar = false) (hΛ : IsBox Λ) (hc : Cold n t w E β)
    (x y : T) {v : V} (hv : reciprocal v) :
    exp (-((chargeCost t + 1/β)*pathLoss x y v)) ≤ Gv w E β v Λ x y := by
  obtain ⟨p,hp⟩ := routes_exist x y
  obtain ⟨s,h,he,hb⟩ := path_split hp v
  let F := cut p.support (pathVec p v)
  have hh (e : Edge) : F e = s e • dir e - dual (-h) e := by
    unfold F
    rw [he,dual_eq,dual_eq,Pi.neg_apply,Pi.neg_apply]
    abel
  let U := fun e => s e • dir e
  have hu (e) : reciprocal (dual (-h) e - U e) := by
    rw [show dual (-h) e - U e = -F e by rw [hh]; exact (neg_sub _ _).symm]
    exact reciprocal_neg (reciprocal_path hv p e)
  have hh' (e : Edge) : edgeCost U 0 e = s e ^ 2 := by
    have hd := dir_sq e
    simp [edgeCost,U,Orientation.sq,dot] at hd ⊢
    linarith only [congrArg (fun t => s e ^ 2 * t) hd]
  apply le_trans (solid_bound hm hΛ hc hh (reciprocal_periodic (reciprocal_path hv p))
    U hu _ hb (fun S => by simp_rw [hh']; exact hb S))
  apply le_of_eq
  apply expect_congr
  intro z hz
  rw [pos,position_path hp hv,testing,edgeTest,test_restrict _ (edges Λ) _ _ hz.2.2]
  simp [work,F]; rfl
end Melting.Lower

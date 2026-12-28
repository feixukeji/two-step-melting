import Melting.Fine.ChargeMoment
import Melting.Fine.Direction

/-! Longitudinal tests from rotations at bond midpoints. For an affine
interpolant, taking the average at the two ends gives the exact face
integral, including on down triangles. -/
noncomputable section
open Orientation Real Finset
open Melting.Upper.Block
namespace Melting.Fine.Strain

variable {p q : ℝ → ℝ} {k : V}

def trial (p : ℝ → ℝ) (k : V) (e : Edge) :=
  -(profileAt p k (head e)+profileAt p k (tail e)) / (area*length k)

def heightBound (k : V) := 4/length k

lemma area_lower : 1/2 ≤ area := by
  unfold area; linarith [one_le_sqrt.mpr (show (1:ℝ) ≤ 3 by norm_num)]

lemma trial_control (hk : k ≠ 0) (hp : ∀ x, |p x| ≤ 1)
    (hl : ∀ x y, |p x-p y| ≤ |x-y|) : Smooth (trial p k) (heightBound k) := by
  have ht := length_pos hk
  have ha : 0 < area := by linarith [area_lower]
  constructor
  · intro e
    rw [trial,abs_div,abs_neg,abs_of_pos (by positivity : 0 < area*length k),heightBound,
      div_le_div_iff₀ (by positivity) ht]
    have hh (x) : |profileAt p k x| ≤ 1 := hp _
    have he := (abs_add_le _ _).trans (add_le_add (hh (head e)) (hh (tail e)))
    linarith only [mul_le_mul_of_nonneg_right he ht.le,
      mul_le_mul_of_nonneg_right area_lower ht.le]
  · intro A i j hj
    have hx (x y) (hi : i ∈ starEdges x) (hj' : j ∈ starEdges y) :
        |profileAt p k x - profileAt p k y| ≤ length k * (2*(cluster i A).card) := by
      apply (hl _ _).trans
      apply le_trans _ (mul_le_mul_of_nonneg_left (cluster_radius hj x y hi hj') ht.le)
      apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg ht.le (sqrt_nonneg _))).mp
      rw [sq_abs,mul_pow,length_sq,sq_sqrt (sq_nonneg' _),
        show dot k (lat x) - dot k (lat y) = dot k (lat x-lat y) by simp [dot]; ring]
      exact sq_dot_le _ _
    have h₁ := hx (head i) (head j) ((star_end _ _).mpr (.inr rfl)) ((star_end _ _).mpr (.inr rfl))
    have h₂ := hx (tail i) (tail j) ((star_end _ _).mpr (.inl rfl)) ((star_end _ _).mpr (.inl rfl))
    rw [trial,trial,← sub_div,abs_div,abs_of_pos (by positivity : 0 < area*length k),
      div_le_iff₀ (by positivity),neg_sub_neg,abs_sub_comm,add_sub_add_comm]
    apply (abs_add_le _ _).trans
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right area_lower
      (show 0 ≤ length k * (cluster i A).card by positivity)]

lemma trial_curl (hk : k ≠ 0) (f : Face) :
    curl (rot (trial p k)) f = (length k)⁻¹ • affineGrad (profileAt p k) f := by
  have ht := length_pos hk
  have ha : √(3:ℝ) ≠ 0 := by positivity
  obtain ⟨x,c⟩ := f
  cases c <;> ext <;>
    simp [rot,trial,area,affineGrad,planeGrad,curl,J,head,tail,add_right_comm x b a] <;>
    field_simp <;> ring

lemma trial_interior (hk : k ≠ 0) (hp : Profile p q) (x : T) (n : ℕ)
    (f : Face) (hf : f.1 ∈ inner x n) :
    Orientation.sq (defect (trial p k) (planeTest q k (direction k)) (box x n) f) ≤
      16*Orientation.sq k := by
  let H := trial p k
  let Λ := box x n
  have he (e) (hi : e ∈ edges Λ) : extendB Λ (lifted H Λ) e = rot H e := by
    rw [extendB_apply,dite_eq_left hi]; rfl
  have hc : curlRow Λ f (lifted H Λ) = curl (rot H) f := by
    obtain ⟨y,c⟩ := f
    have h₀ : y ∈ Λ := by simp [Λ,inner,box] at *; omega
    have h₁ : y+a ∈ Λ := by simp [Λ,inner,box,a] at *; omega
    have h₂ : y+b ∈ Λ := by simp [Λ,inner,box,b] at *; omega
    change curl (extendB Λ (lifted H Λ)) (y,c) = _
    cases c <;> simp only [curl,↓reduceIte,Bool.false_eq_true] <;>
      repeat rw [he _ (by simp [edge_mem_iff,head,tail,h₀,h₁,h₂])]
  rw [defect,hc,trial_curl hk]
  have hl := length_pos hk
  apply le_of_mul_le_mul_left _ (pow_pos hl 2)
  rw [show length k ^ 2 * (16*Orientation.sq k) = 16*Orientation.sq k ^ 2 by rw [length_sq]; ring]
  apply le_trans _ (hp.approx k f)
  apply le_of_eq
  simp [planeTest,direction,airyField,J,Orientation.sq,dot]
  field_simp; ring

def wall (k : V) := 2 + 18*heightBound k ^ 2

lemma wall_nn (k : V) : 0 ≤ wall k := by unfold wall; positivity

lemma trial_error (hk : k ≠ 0) (hp : Profile p q) (hh : Smooth (trial p k) (heightBound k))
    (hq : ∀ x, |q x| ≤ 1) (x : T) (n : ℕ) :
    defectSum (trial p k) (planeTest q k (direction k)) (box x n) ≤
      96*Orientation.sq k*(n+1:ℝ)^2 + 8*wall k*(n+1:ℝ) := by
  let Λ := box x n
  let D := band x n ×ˢ (univ : Finset Bool)
  let H := trial p k
  let X := extendB Λ (lifted H Λ)
  let h := planeTest q k (direction k)
  have hb (e) : Orientation.sq (X e) ≤ heightBound k ^ 2 := by
    by_cases he : e ∈ edges Λ
    · have hr : X e = H e • J (dir e) := by simp [X,extendB_apply,he,lifted,rot]
      rw [hr,show Orientation.sq (H e • J (dir e)) = H e ^ 2 * Orientation.sq (J (dir e)) by
        simp [Orientation.sq,dot]; ring,dir_unit,mul_one]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hh.bounded e) 2
    · simpa [X,extendB_apply,he] using sq_nonneg (heightBound k)
  have hu (f) : Orientation.sq (defect H h Λ f) ≤ wall k := by
    have he : Orientation.sq (h f) = phaseAt q k f ^ 2 * Orientation.sq (direction k) := by
      simp [h,planeTest,Orientation.sq,dot]; ring
    rw [direction_unit hk,mul_one] at he
    have ha : Orientation.sq (h f) ≤ 1 := by
      rw [he]; simpa [phaseAt] using pow_le_pow_left₀ (abs_nonneg _) (hq (dot k (center f))) 2
    change Orientation.sq (h f - curl X f) ≤ _
    rw [sub_eq_add_neg]
    apply (sq_add_bound _ _).trans
    rw [show Orientation.sq (-curl X f) = Orientation.sq (curl X f) by simp [Orientation.sq,dot]]
    unfold wall
    linarith only [ha,curl_tri _ hb f]
  have hd (f : Face) (hf : f ∈ faces Λ) : Orientation.sq (defect H h Λ f) ≤
      16*Orientation.sq k + if f ∈ D then wall k else 0 := by
    by_cases hi : f.1 ∈ inner x n
    · exact (trial_interior hk hp x n f hi).trans
        (le_add_of_nonneg_right (by split; exact wall_nn _; exact le_rfl))
    · have hm : f ∈ D := by
        refine mem_product.mpr ⟨mem_sdiff.mpr ⟨?_,hi⟩,mem_univ _⟩
        have hf' := face_band f hf
        simp [Λ,Fine.band,box] at *; omega
      rw [ite_eq_left hm]
      exact (hu f).trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (sq_nonneg' k)))
  apply (sum_le_sum hd).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
  have hf : ((faces Λ).card:ℝ) ≤ 6*(n+1:ℝ)^2 := by
    have h := card_faces_le Λ
    rw [show Λ = box x n from rfl,card_box] at h
    exact_mod_cast h
  have hD : (((faces Λ).filter fun f => f ∈ D).card:ℝ) ≤ 8*(n+1:ℝ) := by
    have he : D.card = 8*(n+1) := by simp [D,card_band]; ring
    exact_mod_cast (card_le_card (show (faces Λ).filter (fun f => f ∈ D) ⊆ D from
      fun _ h => (mem_filter.mp h).2)).trans_eq he
  linarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg' k),
    mul_le_mul_of_nonneg_right hD (wall_nn k)]

end Melting.Fine.Strain

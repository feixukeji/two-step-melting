import Melting.Fine.Upper.Bounds
import Melting.Fine.Upper.Transfer

/-! The two star insertions are a uniformly bounded Fourier tilt.
Their value on the corrected rotation differs by a bounded amount
from the prescribed central heights. -/
noncomputable section
open Orientation Real Finset
open Melting.Upper.Block
namespace Melting.Fine.Upper

def mark (x : T) (e : Edge) :=
  if e ∈ starEdges x then ((2*π)⁻¹ : ℝ) • adj (J (dir e)) else 0
def source (x y : T) := mark x - mark y
variable {Λ : Region} {x y : T} {H : T → ℝ} {w β : ℝ}

lemma mark_bound (x : T) (e : Edge) : Strain.size (mark x e) ≤ 8 := by
  unfold mark
  split
  · rw [Strain.size_smul]
    have hh := adj_bound (J (dir e))
    rw [dir_unit] at hh
    have ha : ∀ v : V, Strain.size v ≤ 2*‖v‖^2 := by
      intro v
      have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le v) 2
      have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le v) 2
      rw [Real.norm_eq_abs,sq_abs] at h₁ h₂
      unfold Strain.size; linarith
    have hp : (2*π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [pi_gt_three])
    have hk := pow_le_one₀ (by positivity) hp (n := 2)
    apply (mul_le_of_le_one_left (Strain.size_nonneg _) hk).trans
    linarith only [hh,ha (adj (J (dir e)))]
  · norm_num [Strain.size]

lemma source_bound (Λ : Region) (x y : T) : normSq (edges Λ) (source x y) ≤ 384 := by
  let S := starEdges x ∪ starEdges y
  let f := fun e => Strain.size (source x y e)
  have h (e) : f e ≤ 32 := by
    have hh (u v : V) : Strain.size (u-v) ≤ 2*(Strain.size u + Strain.size v) := by
      simp only [Strain.size,Prod.fst_sub,Prod.snd_sub]
      linarith only [sq_nonneg (u.1+v.1),sq_nonneg (u.2+v.2)]
    exact (hh (mark x e) (mark y e)).trans (by linarith [mark_bound x e,mark_bound y e])
  change (∑ e ∈ edges Λ, f e) ≤ _
  rw [← sum_subset (inter_subset_left (s₁ := edges Λ) (s₂ := S)) (by
    intro e he hn
    have hm : e ∉ S := fun hh => hn (mem_inter.mpr ⟨he,hh⟩)
    simp only [S,mem_union,not_or] at hm
    simp [f,source,mark,hm,Strain.size])]
  apply le_trans (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun e _ _ => Strain.size_nonneg _))
  apply le_trans (sum_le_sum fun e _ => h e)
  have hs : S.card ≤ 12 := (card_union_le _ _).trans (by rw [star_size,star_size])
  rw [sum_const,nsmul_eq_mul]
  linarith [show (S.card:ℝ) ≤ 12 by exact_mod_cast hs]

def score (x : T) (U : Edge → V) := ∑ e ∈ starEdges x, dot (adj (J (dir e))) (U e)

lemma mark_gain (hx : x ∈ Λ) (U : Edge → V) : gain Λ (mark x) U = score x U := by
  have hs : starEdges x ⊆ edges Λ := fun e he => mem_biUnion.mpr ⟨x,hx,he⟩
  rw [gain,← sum_subset hs (fun e _ hn => by simp [mark,hn,dot]),mul_sum]
  apply sum_congr rfl
  intro e he
  simp [mark,he,dot]; field_simp

lemma source_gain (hx : x ∈ Λ) (hy : y ∈ Λ) (U : Edge → V) :
    gain Λ (source x y) U = score x U - score y U := by
  rw [← mark_gain hx,← mark_gain hy,gain,gain,gain,← mul_sub,← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by simp [source,dot]; ring

lemma dot_adj (v u : V) : dot (adj v) (Strain.coords u) = dot v u := by
  have he (x) : dot (adj v) x = dot v (cart x) := by simp [adj,dot,area,cart]; ring
  rw [he,show cart (Strain.coords u) = u from cart_latticeCoords u]

lemma test_source (hx : x ∈ Λ) (hy : y ∈ Λ) (z : Sample Λ) :
    test (source x y) (bondsAt Λ z) = 6 * (omega x (fill Λ 0 z)-omega y (fill Λ 0 z)) := by
  let V' := fun e => Strain.coords (sampleB z e)
  have he : test (source x y) (bondsAt Λ z) = gain Λ (source x y) V' := by
    rw [test,gain,← sum_attach (edges Λ),univ_eq_attach]; rfl
  rw [he,source_gain hx hy]
  simp only [score,V',dot_adj,sampleB,omega]
  ring

lemma score_approx (hw : 0 < w) (hg : ∀ e, |grad H e| ≤ 1) (x : T) :
    |score x (turn w H) - 6*H x| ≤ 168 := by
  have hu (e) (he : e ∈ starEdges x) :
      |dot (adj (J (dir e))) (turn w H e) - H x| ≤ 28 := by
    have ht : |H (tail e)-H x| ≤ 1 := by
      rcases (star_end _ _).mp he with hx|hx
      · simp [hx]
      · rw [hx,abs_sub_comm]; exact hg e
    have h₁ := turn_norm hw H e
    have h₂ := stress_sup (by norm_num : (0:ℝ) ≤ 1) hg e
    have h₃ : ‖turn w H e - H x • d rotation e‖ ≤ 7 := by
      apply (norm_sub_le_norm_sub_add_norm_sub _ (H (tail e) • d rotation e) _).trans
      rw [← sub_smul,norm_smul,Real.norm_eq_abs]
      have hr : ‖d rotation e‖ ≤ 2 := by rw [rot_diff]; exact Melting.Upper.Twist.tangent_bound _
      linarith only [h₁,h₂,hg e,mul_le_mul ht hr (norm_nonneg _) zero_le_one]
    have h₄ : ‖adj (J (dir e))‖ ≤ 2 := by
      have hh := adj_bound (J (dir e)); rw [dir_unit] at hh; nlinarith
    have h₅ : dot (adj (J (dir e))) (d rotation e) = 1 := by
      rw [rot_diff]
      exact (dot_adj _ _).trans (dir_unit e)
    have hn (u v : V) (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 7) : |dot u v| ≤ 28 := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs,← Real.norm_eq_abs,← Real.norm_eq_abs]
      exact (add_le_add (mul_le_mul ((norm_fst_le u).trans hu) ((norm_fst_le v).trans hv)
        (norm_nonneg _) (by norm_num)) (mul_le_mul ((norm_snd_le u).trans hu)
          ((norm_snd_le v).trans hv) (norm_nonneg _) (by norm_num))).trans (by norm_num)
    convert hn _ _ h₄ h₃ using 2
    simp [dot] at h₅ ⊢
    linarith only [congrArg (fun t => H x*t) h₅]
  have h₀ : (6:ℝ)*H x = ∑ _e ∈ starEdges x, H x := by simp [star_size]
  rw [score,h₀,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum hu)
  norm_num [star_size]

end Melting.Fine.Upper

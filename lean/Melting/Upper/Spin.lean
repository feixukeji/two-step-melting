import Melting.Upper.Joint
import Melting.Upper.Contour

/-! The conditional Gaussian character. Identify its optimizing shift and
bound its cost independently of the number of sites. -/
noncomputable section
open Orientation Real Finset MeasureTheory
namespace Melting.Upper.Gaussian

variable {Λ : Region} {t : ℝ}

def Bpost (Λ : Region) (t : ℝ) : BondArray Λ →ₗ[ℝ] BondArray Λ →ₗ[ℝ] ℝ := by
  let f := fun X Y : BondArray Λ => (inner X Y - inner X (op Y) / 14) / t
  have hs (X Y) : f X Y = f Y X := by
    unfold f
    rw [adj X Y,symmetry (op X),symmetry X Y]
  have ha (X Y Z : BondArray Λ) : f (X+Y) Z = f X Z + f Y Z := by
    have h (W) : inner (X+Y) W = inner X W + inner Y W := by
      have hh := inner_sub (X+Y) Y W
      rw [add_sub_cancel_right] at hh
      linarith
    unfold f; rw [h,h]; ring
  have hm (c : ℝ) (X Y) : f (c • X) Y = c • f X Y := by
    unfold f
    rw [inner_smul,inner_smul,smul_eq_mul]; ring
  exact LinearMap.mk₂ ℝ f ha hm
    (fun x y z => by rw [hs x,ha,hs y,hs z])
    (fun c x y => by rw [hs x,hm,hs y])

lemma Bpost_apply (t : ℝ) (X Y : BondArray Λ) :
    Bpost Λ t X Y = (inner X Y - inner X (op Y) / 14) / t := rfl

lemma Bpost_symm (t : ℝ) (X Y : BondArray Λ) : Bpost Λ t X Y = Bpost Λ t Y X := by
  rw [Bpost_apply,Bpost_apply,adj X Y,symmetry (op X),symmetry X Y]

lemma Bpost_diag (t : ℝ) (X : BondArray Λ) : Bpost Λ t X X = 2*post t X := by
  rw [Bpost_apply,post,adj,op_self]; ring

lemma post_nonneg (ht : 0 < t) (X : BondArray Λ) : 0 ≤ post t X :=
  (div_nonneg (inner_nonneg _) (by positivity : 0 ≤ 4*t)).trans (post_lower ht X)

lemma post_pos (ht : 0 < t) {X : BondArray Λ} (hx : X ≠ 0) : 0 < post t X := by
  have h : 0 < cost X := lt_of_le_of_ne (quad_nonneg _ _) fun h => hx (quad_zero h.symm)
  have hi : 0 < inner X X := by linarith [cost_le X]
  exact (div_pos hi (by positivity : 0 < 4*t)).trans_le (post_lower ht X)

lemma post_line (t : ℝ) (U Z : BondArray Λ) (r : ℝ) :
    post t (r • U+Z) = post t Z + r * Bpost Λ t U Z + r^2 * post t U := by
  have he := Bpost_diag t (r • U+Z)
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    Bpost_diag,Bpost_symm t Z U] at he
  linarith

lemma Bpost_bound (ht : 0 < t) (U Z : BondArray Λ) :
    (Bpost Λ t U Z)^2 ≤ 4 * post t Z * post t U := by
  by_cases h : U = 0
  · subst U
    simp only [map_zero,LinearMap.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow]
    exact mul_nonneg (mul_nonneg (by norm_num) (post_nonneg ht _)) (post_nonneg ht _)
  have hp := post_pos ht h
  have he := post_nonneg ht ((-(Bpost Λ t U Z)/(2*post t U)) • U+Z)
  rw [post_line] at he
  field_simp at he
  linarith only [he]

theorem optimize (ht : 0 < t) (G : BondArray Λ →ₗ[ℝ] ℝ) :
    ∃ U, Bpost Λ t U = G := by
  have hi : Function.Injective (Bpost Λ t) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro u hu
    have h := Bpost_diag t u
    rw [hu,LinearMap.zero_apply] at h
    by_contra hn
    linarith [post_pos ht hn]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_linearMap_self])).mp hi G

def embedMap (Λ : Region) : BondArray Λ →ₗ[ℝ] (Edge → V) where
  toFun := embed
  map_add' x y := by
    funext e; by_cases h : e ∈ edges Λ <;> ext <;> simp [embed,h,cart] <;> ring
  map_smul' r x := by
    funext e; by_cases h : e ∈ edges Λ <;> ext <;> simp [embed,h,cart] <;> ring

def source (Λ : Region) (a : ℝ) := a • (spin 0).comp (embedMap Λ)

lemma source_sq (a : ℝ) (Z : BondArray Λ) : (source Λ a Z)^2 ≤ a^2 * inner Z Z := by
  have hb (e : Edge) : (dot (J (dir e)) (embed Z e))^2 ≤ inner Z Z := by
    apply (sq_dot_le _ _).trans
    rw [dir_unit,one_mul]
    by_cases he : e ∈ edges Λ
    · exact single_le_sum (f := fun i => Orientation.sq (embed Z i))
        (fun _ _ => sq_nonneg' _) he
    · simpa [embed_out Z e he] using inner_nonneg Z
  have hs := sum_mul_sq_le_sq_mul_sq (starEdges 0)
    (fun _ => (1:ℝ)) (fun e => dot (J (dir e)) (embed Z e))
  have ht := sum_le_card_nsmul (starEdges 0)
    (fun e => (dot (J (dir e)) (embed Z e))^2) (inner Z Z) (fun e _ => hb e)
  simp [star_size] at hs ht
  change (a * spin 0 (embed Z))^2 ≤ _
  rw [mul_pow,spin_apply]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [hs,ht]

lemma optimize_cost (ht : 0 < t) (a : ℝ) {U : BondArray Λ} (hu : Bpost Λ t U = source Λ a) :
    post t U ≤ t*a^2 := by
  by_cases h : U = 0
  · have he := Bpost_diag t U
    rw [h,map_zero] at he
    rw [h]
    linarith [show 0 ≤ t*a^2 by positivity]
  have he := source_sq a U
  rw [← hu,Bpost_diag] at he
  have hl := (div_le_iff₀ (by positivity)).mp (post_lower ht U)
  apply le_of_mul_le_mul_right _ (post_pos ht h)
  linarith only [he,mul_le_mul_of_nonneg_left hl (sq_nonneg a)]

end Melting.Upper.Gaussian

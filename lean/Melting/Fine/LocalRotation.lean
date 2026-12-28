import Melting.Fine.Symmetric
import Melting.Upper.Grid

/-! Remove a separate constant rotation on each occupied component
which does not meet the exterior. -/
noncomputable section
open Orientation Real MeasureTheory Finset Melting.Hot
open Melting.Upper (grid link endpoints)
namespace Melting.Fine.Strain
open scoped Classical

variable {Λ : Region} {A : Edges} {e f : Edge} {r : ℝ}

lemma in_cluster (he : e ∈ A) : e ∈ cluster e A :=
  (Hot.select {e} A).choose_spec.1.2.1 e he (mem_singleton_self _)

lemma cluster_subset (hf : f ∈ cluster e A) : cluster f A ⊆ cluster e A := by
  have h := (Hot.select {e} A).choose_spec.1
  have h' : IsPart {f} A (cluster f A) ∧ Rooted neighbors {f} (cluster f A) :=
    (Hot.select {f} A).choose_spec
  intro i hi
  by_contra hn
  rcases h'.2 _ sdiff_subset (show (cluster f A \ cluster e A).Nonempty from
    ⟨i,mem_sdiff.mpr ⟨hi,hn⟩⟩) with ⟨a,ha,he⟩|⟨a,ha,b,hb,hn',hab⟩
  · rw [mem_singleton.mp he] at ha; exact (mem_sdiff.mp ha).2 hf
  · have hb' : b ∈ cluster e A := by_contra fun h => hn' (mem_sdiff.mpr ⟨hb,h⟩)
    exact (mem_sdiff.mp ha).2 (h.2.2 _ (h'.1.1 (mem_sdiff.mp ha).1) _ hb' hab)

lemma cluster_same (he : e ∈ A) (hf : f ∈ A) (h : e ∈ neighbors f) :
    cluster e A = cluster f A := by
  apply Subset.antisymm
  · exact cluster_subset ((Hot.select {f} A).choose_spec.1.2.2 _ he _ (in_cluster hf) h)
  · exact cluster_subset ((Hot.select {e} A).choose_spec.1.2.2 _ hf _ (in_cluster he)
      (neighbor_symm h))

lemma touched_of_cluster {R : Edges} (he : f ∈ cluster e A) (hf : f ∈ R) :
    e ∈ touched R A := by
  have ht := touched_part R A
  have hh := (Hot.select {e} A).choose_spec
  have hs : (cluster e A ∩ touched R A).Nonempty :=
    ⟨f,mem_inter.mpr ⟨he,ht.2.1 _ (hh.1.1 he) hf⟩⟩
  rcases hh.2 _ inter_subset_left hs with ⟨i,hi,h⟩ | ⟨i,hi,j,hj,hn,hij⟩
  · rw [mem_singleton.mp h] at hi; exact (mem_inter.mp hi).2
  · exact False.elim (hn (mem_inter.mpr ⟨hj,ht.2.2 _ (hh.1.1 hj) _
      (mem_inter.mp hi).2 (neighbor_symm hij)⟩))

lemma cluster_radius (hf : f ∈ cluster e A) (x y : T)
    (hx : e ∈ starEdges x) (hy : f ∈ starEdges y) :
    radius x y ≤ 2*(cluster e A).card := by
  have hr : Rooted neighbors (starEdges x) (cluster e A) := by
    intro S hs hn
    rcases (Hot.select {e} A).choose_spec.2 S hs hn with ⟨i,hi,he⟩|h
    · rw [mem_singleton.mp he] at hi; exact .inl ⟨_,hi,hx⟩
    · exact .inr h
  have hh := Upper.rooted_grid (y := y) hr (mem_biUnion.mpr
    ⟨f,hf,(Upper.endpoints_star _ _).mpr hy⟩)
  apply (radius_box x y).trans
  rw [← Upper.grid_int,Int.cast_natCast]
  gcongr

def rot (H : Edge → ℝ) (e : Edge) := H e • J (dir e)
def liftRot (H : Edge → ℝ) (e : Edge) := coords (rot H e)

structure Smooth (H : Edge → ℝ) (B : ℝ) : Prop where
  bounded : ∀ e, |H e| ≤ B
  oscillation : ∀ A e f, f ∈ cluster e A → |H e - H f| ≤ 8 * (cluster e A).card

def pickEdge (S : Edges) : Edge :=
  if h : S.Nonempty then h.choose else 0
def anchor (Λ : Region) (H : Edge → ℝ) (S : Edges) :=
  if Disjoint S (rim Λ) then H (pickEdge S) else 0
def subtracted (Λ : Region) (H : Edge → ℝ) (A : Edges) (e : Edge) :=
  liftRot (fun f => H f - anchor Λ H (cluster f A)) e

lemma local_rotation (ha : A ⊆ edges Λ) (H : Edge → ℝ) (s : ℝ) :
    W Λ r (s • liftRot H) A = W Λ r (s • subtracted Λ H A) A := by
  let j := fun x => pickEdge (A ∩ starEdges x)
  let b := fun x => anchor Λ H (cluster (j x) A)
  let u : Disp Λ := fun i => -s • (b i • coords (J (lat i)))
  have hs {e : Edge} (x) (he : e ∈ A) (hx : e ∈ starEdges x) :
      zeroExtend u x = -s • (anchor Λ H (cluster e A) • coords (J (lat x))) := by
    have hi : (A ∩ starEdges x).Nonempty := ⟨e,mem_inter.mpr ⟨he,hx⟩⟩
    have hj : j x ∈ A ∩ starEdges x := by
      simp only [j,pickEdge,dite_eq_left hi]; exact hi.choose_spec
    have hn : j x ∈ neighbors e := by
      rcases (star_end _ _).mp hx with rfl|rfl
      · exact mem_union_left _ (mem_inter.mp hj).2
      · exact mem_union_right _ (mem_inter.mp hj).2
    have heq := cluster_same (mem_inter.mp hj).1 he hn
    by_cases h : x ∈ Λ
    · simp [zeroExtend,u,h,b,heq]
    · have hr : e ∈ rim Λ := mem_filter.mpr ⟨ha he,by
        rcases (star_end _ _).mp hx with rfl|rfl <;> simp [h]⟩
      have hd : ¬Disjoint (cluster e A) (rim Λ) := not_disjoint_iff.mpr ⟨e,in_cluster he,hr⟩
      simp [zeroExtend,h,anchor,hd]
  rw [← term_shift _ _ u]
  apply integral_congr_ae
  filter_upwards with z
  apply prod_congr rfl
  intro i hi
  rw [link_add]
  congr 1
  have he : Upper.link u i = -s • (anchor Λ H (cluster i A) • coords (J (dir i))) := by
    rw [Upper.link,hs _ hi ((star_end _ _).mpr (.inr rfl)),
      hs _ hi ((star_end _ _).mpr (.inl rfl)),← smul_sub,← smul_sub,← map_sub]
    rw [dir,lat_sub,show ∀ u v, J u - J v = J (u-v) by
      intro a b; ext <;> simp [J] <;> ring]
  simp only [he,Pi.smul_apply,subtracted,liftRot,rot,sub_smul,map_sub,map_smul,smul_sub,neg_smul]
  abel

lemma rot_size (H : Edge → ℝ) (i : Edge) : size (liftRot H i) ≤ 4*(H i)^2 := by
  have h : Orientation.sq (rot H i) = H i ^ 2 := by
    rw [rot,← mul_one (H i ^ 2),← dir_unit i]
    simp [Orientation.sq,dot]; ring
  rw [← h]
  generalize hx : rot H i = v
  unfold liftRot
  rw [hx]
  have hv : cart (coords v) = v := cart_latticeCoords _
  conv_rhs => rw [← hv]
  generalize coords v = u
  simp only [size,cart,Orientation.sq,dot]
  linarith only [sq_nonneg (u.1+u.2),sq_nonneg u.1,sq_nonneg u.2,
    congrArg (fun t => t*u.2^2) (sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]

def workCost (Λ : Region) (A : Edges) (B : ℝ) :=
  256 * (∑ i ∈ edges Λ, ((cluster i A).card:ℝ)^2) + 4*B^2*(touched (rim Λ) A).card

lemma cost_bound {H : Edge → ℝ} {B : ℝ} (hh : Smooth H B) (ha : A ⊆ edges Λ) :
    ∑ i ∈ A, size (subtracted Λ H A i) ≤ workCost Λ A B := by
  let D := touched (rim Λ) A
  have he (i) (hi : i ∈ A) : size (subtracted Λ H A i) ≤
      256*((cluster i A).card:ℝ)^2 + if i ∈ D then 4*B^2 else 0 := by
    apply (rot_size (fun f => H f - anchor Λ H (cluster f A)) i).trans
    by_cases hd : Disjoint (cluster i A) (rim Λ)
    · have hn : (cluster i A).Nonempty := ⟨_,in_cluster hi⟩
      have hj : pickEdge (cluster i A) ∈ cluster i A := by
        rw [pickEdge,dite_eq_left hn]; exact hn.choose_spec
      have ht := pow_le_pow_left₀ (abs_nonneg _) (hh.oscillation _ i _ hj) 2
      rw [sq_abs] at ht
      simp only [anchor,ite_eq_left hd]
      split <;> linarith [sq_nonneg B]
    · obtain ⟨j,hj,hj'⟩ := not_disjoint_iff.mp hd
      have hi' : i ∈ D := touched_of_cluster hj hj'
      rw [anchor,ite_eq_right hd,sub_zero,ite_eq_left hi']
      have ht := pow_le_pow_left₀ (abs_nonneg _) (hh.bounded i) 2
      rw [sq_abs] at ht
      linarith [sq_nonneg ((cluster i A).card:ℝ)]
  apply (sum_le_sum he).trans
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,workCost]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => sq_nonneg _)) (by norm_num))
    (by rw [mul_comm]; gcongr; exact fun i hi => (mem_filter.mp hi).2)

end Melting.Fine.Strain

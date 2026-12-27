import Melting.Upper.Double

/-! Uniform local extension bound at one subdivision. Only three old
quantities are needed: longitudinal value of a parallel edge, parent
curl, and the curl of one of the four children. -/
noncomputable section
open Orientation Finset
namespace Melting.Upper.Block

def Limited {I : Type} (f : I → ℝ) (B : ℝ) := ∀ S : Finset I, ∑ i ∈ S, f i ≤ B

lemma Limited.pull {I J A : Type} [Fintype A] {f : I → ℝ} {B : ℝ} (h : Limited f B)
    (hp : ∀ i, 0 ≤ f i) (p : J → I) (tag : J → A)
    (hinj : ∀ x y, p x = p y → tag x = tag y → x = y) :
    Limited (fun j => f (p j)) (Fintype.card A * B) := by
  classical
  intro S
  have hi : Function.Injective (fun j => (tag j,p j)) := fun x y hxy =>
    hinj _ _ (congrArg Prod.snd hxy) (congrArg Prod.fst hxy)
  apply le_trans (b := ∑ z ∈ (univ : Finset A) ×ˢ S.image p, f z.2)
  · exact sum_le_sum_of_injOn _ hi.injOn (by
      intro z hz; obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hi⟩)
      (fun _ _ => le_rfl) (fun _ _ _ => hp _)
  rw [sum_product]
  simpa using sum_le_card_nsmul univ (fun _ : A => ∑ i ∈ S.image p, f i) B (fun _ _ => h _)

def oldSite (x : T) (i : Fin 4) (j : Fin 3) : T :=
  x + if i = 3 then (if j = 0 then b else if j = 1 then a else 0) else 0

def oldEdge (e : Edge) := (oldSite (baseCell e.1) (tag e.1) e.2,e.2)
def oldFace (e : Edge) : Face := (baseCell e.1, tag e.1 != 3)
def key (e : Edge) := (tag e.1,e.2)

lemma oldEdge_inj (e f : Edge) (he : oldEdge e = oldEdge f) (hk : key e = key f) : e = f := by
  have ht : tag e.1 = tag f.1 := congrArg Prod.fst hk
  have hj : e.2 = f.2 := congrArg (fun k : Fin 4 × Fin 3 => k.2) hk
  have hh : baseCell e.1 = baseCell f.1 := by
    have h := congrArg Prod.fst he
    simpa only [oldEdge,oldSite,ht,hj,add_left_inj] using h
  exact Prod.ext ((cells_eq _).symm.trans (by rw [ht,hh,cells_eq])) hj

lemma oldFace_inj (e f : Edge) (he : oldFace e = oldFace f) (hk : key e = key f) : e = f := by
  have ht : tag e.1 = tag f.1 := congrArg Prod.fst hk
  have hh : baseCell e.1 = baseCell f.1 := congrArg Prod.fst he
  exact Prod.ext ((cells_eq _).symm.trans (by rw [ht,hh,cells_eq])) (congrArg (fun k : Fin 4 × Fin 3 => k.2) hk)

lemma old_dir (e : Edge) : dir (oldEdge e) = dir e := by
  obtain ⟨x,j⟩ := e
  fin_cases j <;> simp [oldEdge]

set_option maxHeartbeats 750000 in
lemma pieces_formula (X : Edge → V) (Q : Face → Fin 4 → V) (e : Edge) :
    double X Q e = half (X (oldEdge e)) ∨
    ∃ i, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ double X Q e =
      half (X (oldEdge e)) + s • (Q (oldFace e) i - half (curl X (oldFace e))) := by
  obtain ⟨x,j⟩ := e
  suffices ∀ y k l, double X Q (cells y k,l) = half (X (oldEdge (cells y k,l))) ∨
      ∃ i, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ double X Q (cells y k,l) =
        half (X (oldEdge (cells y k,l))) +
        s • (Q (oldFace (cells y k,l)) i - half (curl X (oldFace (cells y k,l)))) by
    simpa only [cells_eq] using this (baseCell x) (tag x) j
  intro y k l
  fin_cases k <;> fin_cases l <;> norm_num [pieces,oldEdge,oldSite,oldFace,curl]
  all_goals right
  · exact ⟨0,Or.inl (by unfold half; module)⟩
  · exact ⟨1,Or.inr (by unfold half; module)⟩
  · exact ⟨2,Or.inl (by unfold half; module)⟩
  · exact ⟨0,Or.inr (by unfold half; module)⟩
  · exact ⟨1,Or.inl (by unfold half; module)⟩
  · exact ⟨2,Or.inr (by unfold half; module)⟩

def total4 (Q : Face → Fin 4 → V) (f : Face) := ∑ i, Orientation.sq (Q f i)
lemma sq_sum {I : Type} [Fintype I] (x : I → V) :
    Orientation.sq (∑ i, x i) ≤ (Fintype.card I:ℝ) * ∑ i, Orientation.sq (x i) := by
  have h (f : I → ℝ) : (∑ i, f i)^2 ≤ (Fintype.card I:ℝ)*∑ i, (f i)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) f
  simp only [Orientation.sq,dot,Prod.fst_sum,Prod.snd_sum,sum_add_distrib]
  rw [mul_add]
  simpa only [pow_two] using add_le_add (h (fun i => (x i).1)) (h (fun i => (x i).2))

lemma piece_bound {X : Edge → V} {Q : Face → Fin 4 → V}
    (hh : ∀ f, ∑ i, Q f i = curl X f) (e : Edge) :
    P (double X Q) e ^ 2 ≤ 3 * P X (oldEdge e)^2 + 15 * total4 Q (oldFace e) := by
  let f := oldFace e
  have h0 : 0 ≤ total4 Q f := sum_nonneg fun _ _ => sq_nonneg' _
  have he : P X (oldEdge e) = dot (dir e) (X (oldEdge e)) := by rw [P,old_dir]
  rw [P]
  rcases pieces_formula X Q e with h|⟨i,s,hs,h⟩
  · rw [h,show dot (dir e) (half (X (oldEdge e))) = P X (oldEdge e)/2 by
      rw [he]; simp [half,dot]; ring]
    unfold f at *
    linarith [sq_nonneg (P X (oldEdge e))]
  have hx : ∀ x, dot (dir e) x ^ 2 ≤ Orientation.sq x := fun x =>
    (sq_dot_le _ _).trans_eq (by rw [dir_sq,one_mul])
  have hi : dot (dir e) (Q f i)^2 ≤ total4 Q f :=
    (hx _).trans (single_le_sum (f := fun j => Orientation.sq (Q f j))
      (fun _ _ => sq_nonneg' _) (mem_univ i))
  have hc : dot (dir e) (curl X f)^2 ≤ 4*total4 Q f := by
    apply (hx _).trans
    rw [← hh]; simpa [total4] using sq_sum (Q f)
  have hd : dot (dir e) (double X Q e) = P X (oldEdge e)/2 +
      s * (dot (dir e) (Q f i) - dot (dir e) (curl X f)/2) := by
    rw [he,h]
    simp [f,half,dot]; ring
  rw [hd]
  change _ ≤ 3*P X (oldEdge e)^2 + 15*total4 Q f
  generalize P X (oldEdge e) = x at *
  generalize dot (dir e) (Q f i) = y at *
  generalize dot (dir e) (curl X f) = z at *
  have ht (u v w : ℝ) : (u+v-w)^2 ≤ 3*(u^2+v^2+w^2) := by
    linarith only [sq_nonneg (u-v),sq_nonneg (u+w),sq_nonneg (v+w)]
  rcases hs with rfl|rfl
  · linarith only [ht (x/2) y (z/2),sq_nonneg x,hi,hc,h0]
  · linarith only [ht (x/2) (-y) (-z/2),sq_nonneg x,hi,hc,h0]

theorem double_cost {X : Edge → V} {Q : Face → Fin 4 → V}
    (hh : ∀ f, ∑ i, Q f i = curl X f) {B C : ℝ}
    (hb : Limited (fun e => P X e ^ 2) B) (hc : Limited (total4 Q) C) :
    Limited (fun e => P (double X Q) e ^ 2) (36*B+180*C) := by
  have h₁ := hb.pull (fun e => sq_nonneg _) oldEdge key oldEdge_inj
  have h₂ := hc.pull (fun f => sum_nonneg fun _ _ => sq_nonneg' _) oldFace key oldFace_inj
  intro D
  apply (sum_le_sum (fun i (_ : i ∈ D) => piece_bound hh i)).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have h₃ := h₁ D
  have h₄ := h₂ D
  norm_num [Fintype.card_prod] at h₃ h₄
  linarith only [h₃,h₄]

end Melting.Upper.Block

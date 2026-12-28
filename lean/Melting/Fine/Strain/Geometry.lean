import Melting.Fine.Strain.Expansion
import Melting.StatementFine
import Melting.Upper.BlockForm
import Melting.HotCost

/-! The active affine field may have circulation at the boundary.
The outer layer of plaquettes also covers all crossing bonds. -/
noncomputable section
open Orientation Real Finset
open Melting.Upper.Block
namespace Melting.Fine.Strain

def applyF (F : Orientation.Strain) : V →ₗ[ℝ] V where
  toFun v := (F 0 0*v.1 + F 0 1*v.2, F 1 0*v.1 + F 1 1*v.2)
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring

def coords : V →ₗ[ℝ] V where
  toFun := latticeCoords
  map_add' _ _ := by ext <;> simp [latticeCoords] <;> ring
  map_smul' _ _ := by ext <;> simp [latticeCoords] <;> ring

def affine (F : Orientation.Strain) (x : T) := applyF F (lat x)
def potential (F : Orientation.Strain) (x : T) := coords (affine F x)
def U (Λ : Region) (F : Orientation.Strain) : BondArray Λ := fun e => d (affine F) e

lemma diff (F : Orientation.Strain) (e : Edge) : d (affine F) e = applyF F (dir e) := by
  simp [d,affine,dir]
lemma coord_diff (F : Orientation.Strain) (e : Edge) :
    d (potential F) e = coords (d (affine F) e) := by simp [d,potential]

lemma uniform (F : Orientation.Strain) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ e, size (d (potential F) e) ≤ M ∧ Orientation.sq (d (affine F) e) ≤ M := by
  let v := fun i : Fin 3 => applyF F (dir (0,i))
  let C := fun i => size (coords (v i)) + Orientation.sq (v i)
  have hc (i) : 0 ≤ C i := add_nonneg (size_nonneg _) (sq_nonneg' _)
  refine ⟨∑ i, C i,sum_nonneg (fun _ _ => hc _),?_⟩
  rintro ⟨x,i⟩
  have he : dir (x,i) = dir (0,i) := by fin_cases i <;> simp
  rw [coord_diff,diff,he]
  have hs := single_le_sum (f := C) (fun i _ => hc i) (mem_univ i)
  exact ⟨le_trans (le_add_of_nonneg_right (sq_nonneg' _)) hs,
    le_trans (le_add_of_nonneg_left (size_nonneg _)) hs⟩

lemma card_box (x : T) (n : ℕ) : (box x n).card = (n+1)^2 := by
  simp [box,Int.card_Icc,pow_two]
  congr 1 <;> omega

lemma box_ne (x : T) (n : ℕ) : (box x n).Nonempty :=
  ⟨x,by simp [box]⟩

def inner (x : T) (n : ℕ) :=
  Finset.Ico x.1 (x.1+n) ×ˢ Finset.Ico x.2 (x.2+n)
def band (x : T) (n : ℕ) :=
  box (x-(1,1)) (n+1) \ inner x n

lemma card_band (x : T) (n : ℕ) : (band x n).card = 4*(n+1) := by
  have hi : inner x n ⊆ box (x-(1,1)) (n+1) := by
    rintro ⟨i,j⟩; simp [inner,box]; omega
  have hh : (inner x n).card = n^2 := by simp [inner,Int.card_Ico,pow_two]
  rw [band,card_sdiff_of_subset hi,card_box,hh]
  exact Nat.sub_eq_of_eq_add (by ring)

lemma rim_bound (x : T) (n : ℕ) : (rim (box x n)).card ≤ 12*(n+1) := by
  have h : rim (box x n) ⊆ band x n ×ˢ (univ : Finset (Fin 3)) := by
    rintro ⟨y,i⟩
    fin_cases i <;> simp [rim,edge_mem_iff,head,tail,band,inner,box,a,b] <;> omega
  apply (card_le_card h).trans
  rw [card_product,card_band,card_univ,Fintype.card_fin]; omega

def boundary (Λ : Region) (F : Orientation.Strain) := curlSq Λ (U Λ F)

lemma boundary_nonneg (Λ : Region) (F : Orientation.Strain) : 0 ≤ boundary Λ F := by
  rw [boundary,curl_eval]; exact sum_nonneg fun _ _ => sq_nonneg' _

variable {M : ℝ} {F : Orientation.Strain}

lemma extend_U {Λ : Region} {e} (he : e ∈ edges Λ) :
    extendB Λ (U Λ F) e = d (affine F) e := by rw [extendB_apply,dite_eq_left he]; rfl

lemma inner_curl {x y : T} {n : ℕ} (hy : y ∈ inner x n) (k : Bool) :
    curl (extendB (box x n) (U (box x n) F)) (y,k) = 0 := by
  have h₀ : y ∈ box x n := by simp [inner,box] at *; omega
  have ha : y+a ∈ box x n := by simp [inner,box,a] at *; omega
  have hb : y+b ∈ box x n := by simp [inner,box,b] at *; omega
  rw [← curl_d (affine F) (y,k)]
  cases k <;> simp only [curl,↓reduceIte,Bool.false_eq_true]
    <;> repeat rw [extend_U (by simp [edge_mem_iff,head,tail,h₀,ha,hb])]

lemma curl_tri (X : Edge → V) (hx : ∀ e, Orientation.sq (X e) ≤ M) (f : Face) :
    Orientation.sq (curl X f) ≤ 9*M := by
  obtain ⟨y,k⟩ := f
  cases k
  · have hh := Upper.Gaussian.tri (X (y+a,1)) (-X (y+b,0)) (X (y,2))
    rw [show Orientation.sq (-X (y+b,0)) = Orientation.sq (X (y+b,0)) by
      simp [Orientation.sq,dot],← sub_eq_add_neg] at hh
    exact hh.trans (by linarith [hx (y+a,1),hx (y+b,0),hx (y,2)])
  · exact (Upper.Gaussian.tri (X (y,0)) (X (y,2)) (X (y,1))).trans
      (by linarith [hx (y,0),hx (y,2),hx (y,1)])

theorem boundary_bound (x : T) (n : ℕ) (hm : 0 ≤ M)
    (h : ∀ e, Orientation.sq (d (affine F) e) ≤ M) :
    boundary (box x n) F ≤ 72*M*(n+1) := by
  let Λ := box x n
  let X := extendB Λ (U Λ F)
  let S := band x n ×ˢ (univ : Finset Bool)
  have hx (e) : Orientation.sq (X e) ≤ M := by
    by_cases he : e ∈ edges Λ
    · rw [show X e = _ from extend_U he]; exact h e
    · simpa [X,extendB_apply,he] using hm
  have ht : (faces Λ).filter (fun f => curl X f ≠ 0) ⊆ S := by
    rintro ⟨y,k⟩ hf
    obtain ⟨hy,hne⟩ := mem_filter.mp hf
    refine mem_product.mpr ⟨mem_sdiff.mpr ⟨?_,fun hi => hne (inner_curl hi k)⟩,mem_univ _⟩
    cases k <;> simp [Λ,box,face_up,face_down,a,b] at hy ⊢ <;> omega
  rw [boundary,curl_eval]
  change (∑ f ∈ faces Λ, Orientation.sq (curl X f)) ≤ _
  rw [← sum_filter_of_ne (p := fun f => curl X f ≠ 0) (fun f _ hn he => hn (by simp [he]))]
  apply le_trans (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg' _))
  apply le_trans (sum_le_sum fun f _ => curl_tri X hx f)
  simp [S,card_band]; ring_nf; exact le_rfl

end Melting.Fine.Strain

import Melting.Upper.PatchBounds

/-! Patches for the active edges of actual triangular faces. Boundary
edges drop from the rows since the exterior potential is fixed at zero. -/
noncomputable section
open Orientation Finset
namespace Melting.Upper

def cover (Λ : Region) (L : Finset Face) :=
  (edges Λ).filter fun e => ∃ f ∈ L, sign f e ≠ 0

lemma cover_subset (Λ : Region) (L : Finset Face) : cover Λ L ⊆ edges Λ := filter_subset _ _

lemma sign_size (f : Face) (e : Edge) : (if sign f e ≠ 0 then (1:ℝ) else 0) = |sign f e| := by
  unfold sign
  split_ifs <;> simp_all

variable {Λ : Region} {L : Finset Face}

lemma cover_row (hl : L ⊆ faces Λ) (f : ↥L) :
    ∑ e : ↥(cover Λ L), |sign f e| ≤ 3 := by
  have hh := coeff_row Λ ⟨f,hl f.prop⟩
  unfold coeff at hh
  change ∑ e : ↥(edges Λ), |sign f e| ≤ 3 at hh
  rw [← sum_subtype (edges Λ) (fun _ => Iff.rfl) (fun e => |sign f e|)] at hh
  rw [← sum_subtype (cover Λ L) (fun _ => Iff.rfl) (fun e => |sign f e|)]
  exact (sum_le_sum_of_subset_of_nonneg (cover_subset _ _) fun _ _ _ => abs_nonneg _).trans hh

lemma cover_col (hl : L ⊆ faces Λ) (e : ↥(cover Λ L)) :
    (univ.filter (fun f : ↥L => sign f e ≠ 0)).card ≤ 2 := by
  have hh := coeff_col Λ ⟨e,cover_subset _ _ e.prop⟩
  unfold coeff at hh
  change ∑ f : ↥(faces Λ), |sign f e| ≤ 2 at hh
  rw [← sum_subtype (faces Λ) (fun _ => Iff.rfl) (fun f => |sign f e|)] at hh
  have hb : ∑ f : ↥L, |sign f e| ≤ 2 := by
    rw [← sum_subtype L (fun _ => Iff.rfl) (fun f => |sign f e|)]
    exact (sum_le_sum_of_subset_of_nonneg hl fun _ _ _ => abs_nonneg _).trans hh
  simp_rw [← sign_size,sum_boole] at hb
  exact_mod_cast hb

lemma cover_card (hl : L ⊆ faces Λ) : (cover Λ L).card ≤ 3 * L.card := by
  have hb (e : ↥(cover Λ L)) : (1:ℝ) ≤ ∑ f : ↥L, |sign f e| := by
    obtain ⟨f,hf,he⟩ := (mem_filter.mp e.prop).2
    apply le_trans _ (single_le_sum (f := fun i : ↥L => |sign i e|) (fun _ _ => abs_nonneg _)
      (mem_univ (⟨f,hf⟩ : ↥L)))
    simpa [he] using (sign_size f e).le
  have hh := sum_le_sum (s := univ) (fun e _ => hb e)
  rw [sum_comm (f := fun e : ↥(cover Λ L) => fun f : ↥L => |sign f e|)] at hh
  have h := hh.trans (sum_le_sum fun f _ => cover_row hl f)
  simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one,mul_comm _ (3:ℝ)] at h
  exact_mod_cast h

def patchInc (Λ : Region) (L : Finset Face) (f : ↥L) (e : ↥(cover Λ L)) := sign f e

lemma patch_curl (hl : L ⊆ faces Λ) (X : Edge → CV) (hx : ∀ e, e ∉ edges Λ → X e = 0) :
    incidence (patchInc Λ L) (fun e : ↥(cover Λ L) => X e) =
      (fun f : ↥L => curl X f) := by
  funext f
  have h := congrFun (incidence_curl Λ X hx) (⟨f,hl f.prop⟩ : ↥(faces Λ))
  change ∑ e : ↥(edges Λ), (sign f e:ℂ) • X e = curl X f at h
  change ∑ e : ↥(cover Λ L), (sign f e:ℂ) • X e = curl X f
  rw [← sum_subtype (edges Λ) (fun _ => Iff.rfl) (fun e => (sign f e:ℂ) • X e)] at h
  rw [← sum_subtype (cover Λ L) (fun _ => Iff.rfl) (fun e => (sign f e:ℂ) • X e),← h]
  apply sum_subset (cover_subset _ _)
  intro e he hn
  have hz : sign f e = 0 := by
    by_contra hne
    exact hn (mem_filter.mpr ⟨he,f,f.prop,hne⟩)
  simp [hz]

def patchCharge (Λ : Region) (L : Finset Face) (i : ↥(cover Λ L) → T) (f : ↥L) :=
  curl (fun e => if h : e ∈ cover Λ L then i ⟨e,h⟩ else 0) f

lemma patch_integer (hl : L ⊆ faces Λ) (i : ↥(cover Λ L) → T) :
    incidence (patchInc Λ L) (liftArray (vec ∘ i)) = liftArray (vec ∘ patchCharge Λ L i) := by
  let m := fun e => if h : e ∈ cover Λ L then i ⟨e,h⟩ else (0:T)
  have hx (e : Edge) (he : e ∉ edges Λ) : liftR (vec (m e)) = 0 := by
    have hn : e ∉ cover Λ L := fun h => he (cover_subset _ _ h)
    simp [m,hn,vec,liftR]
  have he : liftArray (vec ∘ i) = (fun e : ↥(cover Λ L) => liftR (vec (m e))) := by
    funext e; simp [liftArray,m]
  rw [he,patch_curl hl _ hx]
  funext f
  change curl (fun e => liftR (vec (m e))) f = liftR (vec (curl m f))
  unfold curl
  split <;> simp [liftR,vec]

lemma patch_closed (hl : L ⊆ faces Λ) (z : Disp Λ) :
    incidence (patchInc Λ L) (liftArray (link z ∘ Subtype.val)) = 0 := by
  have hx (e : Edge) (he : e ∉ edges Λ) : liftR (link z e) = 0 := by
    rw [edge_mem_iff,not_or] at he
    simp [link,zeroExtend,he]
  have h := patch_curl hl (fun e => liftR (link z e)) hx
  apply h.trans
  funext f
  obtain ⟨⟨x,k⟩,_⟩ := f
  cases k <;> simp [curl,link,tail,head,add_right_comm x a b]

def triangular (hl : L ⊆ faces Λ) (S : Finset Edge) :
    Patch Λ ↥(cover Λ L) ↥L ↥S where
  c := patchInc Λ L
  row := cover_row hl
  col := cover_col hl
  card := by simpa using cover_card hl
  cover := Subtype.val
  select := Subtype.val
  charge := patchCharge Λ L
  curl := patch_integer hl
  closed := patch_closed hl

end Melting.Upper

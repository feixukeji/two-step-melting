import Melting.HotPin
import Melting.RightInverse
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
open Orientation
namespace Melting.Hot

def rot : T →+ T where
  toFun := R
  map_zero' := by simp [R]
  map_add' := R_add

lemma rot_injective : Function.Injective rot := by
  intro x y h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp [rot,R] at h₁ h₂
  exact Prod.ext (by omega) (by omega)

abbrev Residue := T ⧸ rot.range
def residue := QuotientAddGroup.mk' rot.range
lemma residue_R (z : T) : residue (R z) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr ⟨z,rfl⟩

lemma curl_residue (z : Config) (f : Face) :
    curl (fun e => residue (z.1.2 e)) f = residue (Q z f) := by
  rw [Q,map_add,map_zsmul,residue_R,smul_zero,add_zero]
  unfold burgers curl
  split <;> simp only [map_add,map_sub,map_zsmul,residue_R,smul_zero,sub_zero]

variable {Λ : Region}

theorem residue_potential (hΛ : IsBox Λ) (z : Config)
    (hσ : ∀ e, e ∉ edges Λ → z.1.2 e = 0) (hq : ∀ f ∈ faces Λ, Q z f = 0) :
    ∃! v : T → Residue, (∀ x, x ∉ Λ → v x = 0) ∧
      ∀ e, residue (z.1.2 e) = v (head e) - v (tail e) := by
  let X := fun e => residue (z.1.2 e)
  have hi (e) (he : e ∉ edges Λ) : X e = 0 := by simp [X,hσ e he]
  have hc (f : Face) : curl X f = 0 := by
    by_cases hf : f ∈ faces Λ
    · unfold X; rw [curl_residue,hq f hf,map_zero]
    · exact inactive_curl X hi f hf
  obtain ⟨v,_,hv⟩ := closed_potential X hc
  obtain ⟨t,ht⟩ := exterior_constant hΛ v (fun e he =>
    sub_eq_zero.mp ((hv e).symm.trans (hi e he)))
  refine ⟨fun x => v x - t,⟨fun x hx => sub_eq_zero.mpr (ht x hx),
    fun e => (hv e).trans (by simp only [sub_sub_sub_cancel_right])⟩,?_⟩
  rintro u ⟨hu,hd⟩
  apply sub_eq_zero.mp
  apply forest_unique (Λ := Λ)
  · intro x hx; simp [hu _ hx,ht _ hx]
  · intro x _
    have h := (hd (x,0)).symm.trans (hv (x,0))
    simp [head,tail] at h
    rw [Pi.sub_apply,Pi.sub_apply,sub_eq_iff_eq_add.mp h]; abel

/-- A unique lift with a fixed transversal for T/Γ. -/
theorem gamma_coordinates (hΛ : IsBox Λ) (z : Config)
    (hσ : ∀ e, e ∉ edges Λ → z.1.2 e = 0) (hq : ∀ f ∈ faces Λ, Q z f = 0)
    (r : Residue → T) (hr : ∀ t, residue (r t) = t) (h₀ : r 0 = 0) :
    ∃! p : (T → Residue) × (Edge → T),
      (∀ x, x ∉ Λ → p.1 x = 0) ∧ (∀ e, e ∉ edges Λ → p.2 e = 0) ∧
      ∀ e, z.1.2 e = r (p.1 (head e)) - r (p.1 (tail e)) + R (p.2 e) := by
  obtain ⟨v,⟨ho,hv⟩,hu⟩ := residue_potential hΛ z hσ hq
  have hh (e) : z.1.2 e - (r (v (head e)) - r (v (tail e))) ∈ rot.range := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change residue _ = 0
    rw [map_sub,map_sub,hr,hr,hv,sub_self]
  choose m hm using fun e => AddMonoidHom.mem_range.mp (hh e)
  have he (e) : z.1.2 e = r (v (head e)) - r (v (tail e)) + R (m e) := by
    change _ = _ + rot _
    rw [hm]; abel
  refine ⟨(v,m),⟨ho,?_,he⟩,?_⟩
  · intro e h
    apply rot_injective
    have hi := (not_or.mp (mt (edge_mem_iff Λ e).mpr h))
    simp [hm,hσ e h,ho _ hi.1,ho _ hi.2,h₀]
  · rintro ⟨u,n⟩ ⟨ho',_,he'⟩
    change ∀ e, z.1.2 e = r (u (head e)) - r (u (tail e)) + R (n e) at he'
    have h : u = v := hu u ⟨ho',fun e => by rw [he',map_add,map_sub,residue_R,hr,hr,add_zero]⟩
    subst u
    exact Prod.ext rfl (funext fun e => rot_injective (add_left_cancel ((he' e).symm.trans (he e))))

end Melting.Hot

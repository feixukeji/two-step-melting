import Melting.Spokes

noncomputable section
open Orientation
namespace Melting
variable {Λ : Region}

/-- Propagation from one face of a star through its six spokes. -/
lemma face_star_iff (P : Face → Prop) (x : T)
    (h : ∀ e ∈ starEdges x, P (leftFace e) ↔ P (rightFace e))
    (f : Face) (hf : f ∈ starFaces x) : P f ↔ P (x,true) := by
  have h₀ : P (x-a,false) ↔ P (x,true) := h (x,1) (by simp [starEdges])
  have h₁ : P (x-a,true) ↔ P (x,true) := (h (x-a,2) (by simp [starEdges])).trans h₀
  have h₂ : P (x-b,false) ↔ P (x,true) := (h (x,0) (by simp [starEdges])).symm
  have h₃ : P (x-a-b,false) ↔ P (x,true) := (h (x-a,0) (by simp [starEdges])).symm.trans h₁
  have h₄ : P (x-b,true) ↔ P (x,true) := (h (x-b,2) (by simp [starEdges])).trans h₂
  simp only [starFaces,Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact Iff.rfl | assumption

theorem dual_connected (hΛ : IsBox Λ) (P : Face → Prop)
    (h : ∀ e ∈ edges Λ, P (leftFace e) ↔ P (rightFace e)) :
    ∀ f ∈ faces Λ, ∀ g ∈ faces Λ, P f ↔ P g := by
  have star (x) (hx : x ∈ Λ) := face_star_iff P x (fun e he =>
    h e (Finset.mem_biUnion.mpr ⟨x,hx,he⟩))
  obtain ⟨l,r,d,u,box⟩ := hΛ.2
  have up (x : T) (hx : x ∈ Λ) : P (x,true) ↔ P ((l,d),true) := by
    suffices ∀ n : ℕ, ∀ i j : ℤ, (i,j) ∈ Λ → i-l+(j-d) ≤ n →
        (P ((i,j),true) ↔ P ((l,d),true)) by
      exact this (x.1-l+(x.2-d)).toNat x.1 x.2 hx (by omega)
    intro n
    induction n with
    | zero =>
      intro i j ht h₀
      rw [box] at ht
      rw [show i = l by omega,show j = d by omega]
    | succ n ih =>
      intro i j ht hn
      have hb := (box i j).mp ht
      by_cases hi : i = l
      · by_cases hj : j = d
        · rw [hi,hj]
        · exact (star (i,j) ht ((i,j-1),true) (by simp [starFaces,b])).symm.trans
            (ih _ _ ((box _ _).mpr (by omega)) (by omega))
      · exact (star (i,j) ht ((i-1,j),true) (by simp [starFaces,a])).symm.trans
          (ih _ _ ((box _ _).mpr (by omega)) (by omega))
  have all (f) (hf : f ∈ faces Λ) : P f ↔ P ((l,d),true) := by
    obtain ⟨x,hx,hf⟩ := Finset.mem_biUnion.mp hf
    exact (star x hx f hf).trans (up x hx)
  exact fun f hf g hg => (all f hf).trans (all g hg).symm

variable {M : Type} [AddCommGroup M]

def circulation : (Edge → M) →+ (Face → M) where
  toFun := curl
  map_zero' := by funext f; simp [curl]
  map_add' X Y := by
    funext f
    simp only [curl,Pi.add_apply]
    split <;> abel

lemma route_charge (hΛ : IsBox Λ) (m : M) (r f : Face)
    (hr : r ∈ faces Λ) (hf : f ∈ faces Λ) :
    ∃ X : Edge → M, (∀ e, e ∉ edges Λ → X e = 0) ∧
      circulation X = Pi.single f m - Pi.single r m := by
  let P := fun g => ∃ X : Edge → M, (∀ e, e ∉ edges Λ → X e = 0) ∧
      circulation X = Pi.single g m - Pi.single r m
  have hp : P r := ⟨0,fun _ _ => rfl,by simp⟩
  refine (dual_connected hΛ P ?_ r hr f hf).mp hp
  intro e he
  have hh : circulation (Pi.single e m) =
      Pi.single (leftFace e) m - Pi.single (rightFace e) m := by
    funext g
    change curl _ _ = _
    rw [Hot.curl_one]; simp [Pi.single_apply]
  have hz (j) (hj : j ∉ edges Λ) : (Pi.single e m : Edge → M) j = 0 :=
    Pi.single_eq_of_ne (by rintro rfl; contradiction) _
  constructor
  · rintro ⟨X,hx,hc⟩
    exact ⟨X-Pi.single e m,fun j hj => by simp [hx j hj,hz j hj],
      by rw [map_sub,hc,hh]; abel⟩
  · rintro ⟨X,hx,hc⟩
    exact ⟨X+Pi.single e m,fun j hj => by simp [hx j hj,hz j hj],
      by rw [map_add,hc,hh]; abel⟩

theorem solve_curl (hΛ : IsBox Λ) (q : Face → M) (hq : ∀ f, f ∉ faces Λ → q f = 0)
    (hn : ∑ f ∈ faces Λ, q f = 0) :
    ∃ X : Edge → M, (∀ e, e ∉ edges Λ → X e = 0) ∧ curl X = q := by
  obtain ⟨x,hx⟩ := hΛ.1
  let r : Face := (x,true)
  have hr : r ∈ faces Λ := (face_up Λ x).mpr (.inl hx)
  choose! X hX hq' using fun f (hf : f ∈ faces Λ) => route_charge hΛ (q f) r f hr hf
  refine ⟨∑ f ∈ faces Λ, X f,fun e he => ?_,?_⟩
  · rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun f hf => hX f hf e he
  · change circulation _ = _
    rw [map_sum,Finset.sum_congr rfl hq',Finset.sum_sub_distrib]
    funext f
    rw [Pi.sub_apply,Finset.sum_apply,Finset.sum_apply,Finset.sum_pi_single]
    have he : (∑ g ∈ faces Λ, (Pi.single r (q g) : Face → M) f) = 0 := by
      by_cases h : f = r <;> simp [h,hn]
    rw [he,sub_zero]
    split
    · rfl
    next h => exact (hq _ h).symm

theorem realize (hΛ : IsBox Λ) (b : Face → T) (c₀ : Face → ℤ)
    (hb : ∀ f, f ∉ faces Λ → b f = 0) (hc : ∀ f, f ∉ faces Λ → c₀ f = 0)
    (hn : ∑ f ∈ faces Λ, b f = 0) (hm : ∑ f ∈ faces Λ, c₀ f = 0) :
    ∃ z : Config, (∀ e, e ∉ edges Λ → z.1.2 e = 0 ∧ z.2 e = 0) ∧
      burgers z = b ∧ c z = c₀ := by
  obtain ⟨s,hs,he⟩ := solve_curl hΛ c₀ hc hm
  obtain ⟨t,ht,hh⟩ := solve_curl hΛ b hb hn
  refine ⟨((0,fun e => t e + s e • R (head e)),s),fun e h => by simp [hs e h,ht e h],?_,he⟩
  simpa [burgers] using hh

end Melting

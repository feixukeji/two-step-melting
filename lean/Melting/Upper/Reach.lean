import Melting.Upper.Decorations

/-! A source polymer reaching the coarse boundary has at least m edges.
Using the three integer strip coordinates gives the exact distance. -/
noncomputable section
open Orientation Finset Melting.Tree
namespace Melting.Upper

lemma hex_mem (m : ℕ) (x : T) :
    x ∈ hex m ↔ |x.1| < (m:ℤ) ∧ |x.2| < (m:ℤ) ∧ |x.1+x.2| < (m:ℤ) := by
  simp only [hex,mem_filter,mem_product,mem_Icc,abs_lt]
  omega

lemma hex_mono {m n : ℕ} (hm : m ≤ n) : hex m ⊆ hex n := by
  intro x hx
  rw [hex_mem] at hx ⊢
  omega

lemma hex_near {m : ℕ} {e : Edge} {x : T} (he : e ∈ starEdges x) (hx : x ∈ hex m) :
    tail e ∈ hex (m+1) ∧ head e ∈ hex (m+1) := by
  obtain ⟨p,k⟩ := e
  rw [star_end] at he
  rw [hex_mem] at hx
  fin_cases k <;> simp [tail,head,hex_mem,abs_lt,abs_le] at he hx ⊢ <;>
    rcases he with rfl|rfl <;> simp [a,b] at * <;> omega

def boundaryHit (m : ℕ) (S : Finset Edge) :=
  ∃ e ∈ S, tail e ∉ hex m ∨ head e ∉ hex m

private lemma crossing {m k : ℕ} {S : Finset Edge} (hk : k < m)
    (hs : Hot.Rooted Hot.neighbors (starEdges 0) S) (he : boundaryHit m S) :
    ∃ e ∈ S, (tail e ∉ hex (k+1) ∨ head e ∉ hex (k+1)) ∧
      tail e ∈ hex (k+2) ∧ head e ∈ hex (k+2) := by
  let R := S.filter fun e => tail e ∉ hex (k+1) ∨ head e ∉ hex (k+1)
  have hr : R.Nonempty := by
    obtain ⟨e,he,h⟩ := he
    exact ⟨e,mem_filter.mpr ⟨he,h.imp (fun hn hx => hn (hex_mono hk hx)) (fun hn hx => hn (hex_mono hk hx))⟩⟩
  rcases hs R (filter_subset _ _) hr with ⟨e,he,hs⟩|⟨e,he,f,hf,hn,h⟩
  · obtain ⟨_,hx⟩ := mem_filter.mp he
    have hh := hex_near hs (show (0:T) ∈ hex k.succ by simp [hex_mem])
    exact ⟨e,(mem_filter.mp he).1,hx,hh⟩
  · obtain ⟨he',hx⟩ := mem_filter.mp he
    have hh : tail f ∈ hex (k+1) ∧ head f ∈ hex (k+1) := by
      simpa [R,hf] using hn
    refine ⟨e,he',hx,?_⟩
    rcases mem_union.mp h with h|h
    · exact hex_near h hh.1
    · exact hex_near h hh.2

theorem reach_hex {m : ℕ} {S : Finset Edge} (hs : Hot.Rooted Hot.neighbors (starEdges 0) S)
    (he : boundaryHit m S) : m ≤ S.card := by
  have hh (k : Fin m) : ∃ e : S,
      (tail e ∉ hex (k.val+1) ∨ head e ∉ hex (k.val+1)) ∧
      tail e ∈ hex (k.val+2) ∧ head e ∈ hex (k.val+2) := by
    obtain ⟨e,h₁,h₂⟩ := crossing k.isLt hs he
    exact ⟨⟨e,h₁⟩,h₂⟩
  choose f hf using hh
  have hne {i j : Fin m} (h : i < j) : f i ≠ f j := by
    intro hij
    have h' := (hf i).2
    rw [hij] at h'
    have hle : i.val+2 ≤ j.val+1 := by omega
    exact (hf j).1.elim (fun ht => ht (hex_mono hle h'.1)) (fun ht => ht (hex_mono hle h'.2))
  have hi : Function.Injective f := by
    intro i j h
    exact le_antisymm (le_of_not_gt fun h' => hne h' h.symm) (le_of_not_gt fun h' => hne h' h)
  simpa using Fintype.card_le_of_injective f hi

theorem source_at_boundary {P : Type} [DecidableEq P] {A : Polymer P T} (d : Decorated A)
    {m : ℕ} {D : Finset P}
    (hm : ∀ i ∈ D, A.bound i ≤ (activity^3)^(d.marked i).card * activity^(d.selected i).card)
    (hs : ∀ i, (A.sites i).Nonempty)
    {w : P → ℝ} {v : P → ℂ} (hw : ∀ i, |w i| ≤ A.bound i) (hv : ∀ i, ‖v i‖ ≤ A.bound i)
    (hh : ∀ i ∈ A.atSite D 0, v i ≠ 0 → boundaryHit m (d.support i)) :
    ‖∑ i ∈ A.atSite D 0, v i * (A.Z w (A.away D i) : ℂ)‖ ≤
      (1/8) * Real.exp (-7*m) * A.Z w D := by
  refine source_component hw hs (decorated_small d D hm) 0 v hv m ?_
  intro i hi hne
  have h := reach_hex (d.rooted i 0 (mem_filter.mp hi).2) (hh i hi hne)
  rw [d.size] at h
  exact_mod_cast h

end Melting.Upper

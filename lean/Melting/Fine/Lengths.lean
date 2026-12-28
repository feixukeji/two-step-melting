import Melting.StatementFine

/-! The same volume limit along arbitrary diverging side lengths,
without a nesting assumption on the translated boxes. -/
noncomputable section
open Orientation Filter
open scoped Topology
namespace Melting.Fine

variable {X : Type} [TopologicalSpace X] {f : Region → X} {u : X}

theorem BoxLimit.uniform (h : BoxLimit f u) (s : Set X) (hs : s ∈ 𝓝 u) :
    ∀ᶠ n in atTop, ∀ x, f (box x n) ∈ s := by
  classical
  have pick (n : ℕ) : ∃ z, f (box z n) ∈ s → ∀ x, f (box x n) ∈ s := by
    by_cases hp : ∀ x, f (box x n) ∈ s
    · exact ⟨0,fun _ => hp⟩
    push Not at hp
    obtain ⟨z,hz⟩ := hp
    exact ⟨z,fun h => (hz h).elim⟩
  choose z hz using pick
  have he : ∀ᶠ n in atTop, f (box (z n) n) ∈ s := h z hs
  exact he.mono fun n hn => hz n hn

theorem BoxLimit.along (h : BoxLimit f u) {ι : Type} {l : Filter ι}
    (x : ι → T) {n : ι → ℕ} (hn : Tendsto n l atTop) :
    Tendsto (fun i => f (box (x i) (n i))) l (𝓝 u) := by
  intro s hs
  exact (hn.eventually (h.uniform s hs)).mono fun i hi => hi (x i)

end Melting.Fine

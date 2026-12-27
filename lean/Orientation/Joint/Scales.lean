import Orientation.Joint.Transition

/-! Dyadic scales in lattice coordinates. The two faces of a lattice
cell may have zero distance, which only affects the initial packing count. -/
noncomputable section
open Finset
open scoped Classical
namespace Orientation.Joint

def sep (f g : Face) : ℕ := (boxDist f.1 g.1).toNat
@[simp] lemma sep_self (f : Face) : sep f f = 0 := by simp [sep,boxDist]
lemma sep_comm (f g : Face) : sep f g = sep g f := by simp [sep,boxDist,abs_sub_comm]

@[simp] lemma sep_le {f g : Face} {n : ℕ} : sep f g ≤ n ↔ boxDist f.1 g.1 ≤ n := by
  unfold sep; omega

lemma sep_tri (f g h : Face) : sep f h ≤ sep f g + sep g h := by
  simp only [sep,boxDist,abs_eq_max_neg]; omega

def fits (S : Finset Face) (j : ℕ) := ∀ f ∈ S, ∀ g ∈ S, sep f g ≤ 2^j

lemma fits_some (S : Finset Face) : ∃ j, fits S j := by
  let m := S.sup (fun f => S.sup (sep f))
  refine ⟨m,fun f hf g hg => le_trans ?_ (Nat.lt_two_pow_self (n := m)).le⟩
  exact (le_sup (f := sep f) hg).trans (le_sup (f := fun x => S.sup (sep x)) hf)

def level (S : Finset Face) := Nat.find (fits_some S)
lemma fits_level (S : Finset Face) : fits S (level S) := Nat.find_spec (fits_some S)

lemma level_le {S : Finset Face} {j : ℕ} : level S ≤ j ↔ fits S j := by
  refine ⟨fun h f hf g hg => (fits_level S f hf g hg).trans ?_,Nat.find_min' (fits_some S)⟩
  exact Nat.pow_le_pow_right (by decide) h

lemma level_mono {S T : Finset Face} (h : S ⊆ T) : level S ≤ level T :=
  level_le.mpr fun f hf g hg => fits_level T f (h hf) g (h hg)

def stop (k : ℕ) (S : Finset Face) := k + level S + level S / 2

lemma stop_mono (k : ℕ) {S T : Finset Face} (h : S ⊆ T) :
    stop k S ≤ stop k T := by unfold stop; have := level_mono h; omega

lemma level_stop (k : ℕ) (S : Finset Face) : level S ≤ stop k S := by unfold stop; omega

def near (j : ℕ) (S T : Finset Face) := ∃ f ∈ S, ∃ g ∈ T, sep f g ≤ 2^j

variable {i j k : ℕ} {S T U V : Finset Face}

lemma near.symm (h : near j S T) : near j T S := by
  obtain ⟨f,hf,g,hg,hh⟩ := h
  exact ⟨g,hg,f,hf,(sep_comm _ _).le.trans hh⟩

lemma near.mono (h : near i S T) (hij : i ≤ j) (hs : S ⊆ U) (ht : T ⊆ V) :
    near j U V := by
  obtain ⟨f,hf,g,hg,hh⟩ := h
  exact ⟨f,hs hf,g,ht hg,hh.trans (Nat.pow_le_pow_right (by decide) hij)⟩

lemma near_union : near j (S ∪ T) U ↔ near j S U ∨ near j T U := by
  simp only [near,mem_union,or_and_right,exists_or]

lemma near_self (hn : S.Nonempty) (j : ℕ) : near j S S := by
  obtain ⟨f,hf⟩ := hn
  exact ⟨f,hf,f,hf,by simp⟩

lemma near_of_level (hS : S.Nonempty) (hT : T.Nonempty) (hs : S ⊆ U) (ht : T ⊆ U)
    (hl : level U ≤ j) : near j S T := by
  obtain ⟨f,hf⟩ := hS
  obtain ⟨g,hg⟩ := hT
  exact ⟨f,hf,g,hg,level_le.mp hl _ (hs hf) _ (ht hg)⟩

def live (F : Finset Face) (k j : ℕ) (b : Block) :=
  ¬neutral F b ∨ j ≤ stop k b.S

def sparse (F : Finset Face) (k j : ℕ) (B : Finset Block) :=
  ∀ b ∈ B, ∀ c ∈ B, b ≠ c → ∀ i, i < j → live F k i b → live F k i c →
    ¬near i b.S c.S

def separated (k : ℕ) (B : Finset Block) :=
  ∀ b ∈ B, ∀ c ∈ B, b ≠ c → ¬near (min (stop k b.S) (stop k c.S)) b.S c.S

def isolated (k : ℕ) (b : Block) :=
  ∀ E : Finset Face, E.Nonempty → E ⊆ b.S → E ≠ b.S → (∑ f ∈ E, b.q f) = 0 →
    near (stop k E) E (b.S \ E)

lemma sound.inside' {F : Finset Face} {b : Block} (hb : sound F b) {o : Face} (ho : o ∈ b.S) :
    inside F b.q o (2^level b.S) := by
  intro f _ hf
  exact sep_le.mp (fits_level b.S o ho f (by_contra fun h => hf (hb.2.2.1 _ h)))

end Orientation.Joint

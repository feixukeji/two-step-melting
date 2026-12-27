import Orientation.Joint.Invariants

/-! Finite separation, including the accounting of all discarded factors.
The induction applies to a fixed linear comparison, so each convex move
can be handled immediately by its four successors. -/
noncomputable section
open Finset
open scoped Classical
namespace Orientation.Joint

def terminal (F : Finset Face) (u : ℝ) (k : ℕ) (b : Block) :=
  sound F b ∧ affordable F u b ∧ isolated k b ∧ neutral F b ∧
    b.fee ≤ 1352 * budget b.S (stop k b.S+1)

variable {Λ : Region} {N : ℕ} {p : Fin N → Sample Λ} {s : Edge → ℝ}
  {h : Face → V} {β r u : ℝ} {F : Finset Face} {k j : ℕ}

private theorem end_round (B : Finset Block) (hp : packing B) (hs : sparse F k j B)
    (hv : ∀ b ∈ B, valid F u k j b) (hc : paying F k j B) (hn : ¬accepts p s h β r (gas B)) :
    ∃ D : Finset Block, packing D ∧ sparse F k (j+1) D ∧
      (∀ d ∈ D, valid F u k (j+1) d) ∧ paid (j+1) D ∧ ¬accepts p s h β r (gas D) := by
  by_cases hf : sparse F k (j+1) B
  · exact ⟨B,hp,hf,fun d hd => (hv d hd).next (hc.finish.member hd),hc.finish,hn⟩
  unfold sparse at hf
  push Not at hf
  obtain ⟨b,hb,c,hc',hne,i,hi,hl,hr,hnear⟩ := hf
  have he : i = j := by
    have hh : ¬ i < j := fun h' => hs b hb c hc' hne _ h' hl hr hnear
    omega
  subst i
  let R := (B.erase b).erase c
  have hm : c ∈ B.erase b := mem_erase.mpr ⟨hne.symm,hc'⟩
  have hB : insert b (insert c R) = B := by
    unfold R; rw [insert_erase hm,insert_erase hb]
  have h₁ : b ∉ insert c R := by unfold R; simp [hne]
  have h₂ : c ∉ R := notMem_erase _ _
  have hsub : R ⊆ B := (erase_subset _ _).trans (erase_subset _ _)
  have hd : Disjoint b.S c.S := hp hb hc' hne
  have ha : apart b R := fun x hx => hp hb (hsub hx)
    (fun he => h₁ (mem_insert_of_mem (he.symm ▸ hx)))
  have ha' : apart c R := fun x hx => hp hc' (hsub hx) (fun he => h₂ (he.symm ▸ hx))
  have hex : ∃ d, Outcome b c d ∧ ¬accepts p s h β r (gas (insert d R)) := by
    by_contra! hall
    apply hn
    rw [← hB]
    exact expand_pair (hv b hb).1 (hv c hc').1 hd ha ha' hall
  obtain ⟨d,hout,hbad⟩ := hex
  have hprev (t : ℕ) (ht : t < j) := hs b hb c hc' hne t ht (hl.earlier ht.le) (hr.earlier ht.le)
  have hvalid := (hv b hb).move (hv c hc') hd hl hr hnear hprev hout
  have hap := hout.apart' ha ha'
  have h₃ := hap.fresh hvalid.1.1
  have hR : packing R := fun _ hx _ hy => hp (hsub hx) (hsub hy)
  have hs' : sparse F k j (insert b (insert c R)) := hB.symm ▸ hs
  have hc'' : paying F k j (insert b (insert c R)) := hB.symm ▸ hc
  exact end_round (insert d R) (packing_insert hR hap) (hs'.move h₁ h₂ hl hr hout)
    (fun x hx => (mem_insert.mp hx).elim (fun h' => h'.symm ▸ hvalid)
      (fun h' => hv x (hsub h')))
    (hc''.move (hv b hb).1 (hv c hc').1 hl hr hnear hout h₁ h₂ h₃) hbad
termination_by B.card
decreasing_by
  have he := congrArg Finset.card hB
  rw [card_insert_of_notMem h₁,card_insert_of_notMem h₂] at he
  rw [card_insert_of_notMem h₃]
  omega

private theorem last_round {B : Finset Block} (hp : packing B)
    (hs : sparse (faces Λ) k (stop k (faces Λ)+1) B)
    (hv : ∀ b ∈ B, valid (faces Λ) u k (stop k (faces Λ)+1) b)
    (ha : ∀ D : Finset Block, packing D → separated k D →
       (∀ b ∈ D, terminal (faces Λ) u k b) → accepts p s h β r (gas D)) :
    accepts p s h β r (gas B) := by
  have he (D : Finset Block) (hd : D ⊆ B) (hn : ∀ b ∈ D, neutral (faces Λ) b) :
      accepts p s h β r (gas D) := by
    apply ha D (fun _ hx _ hy => hp (hd hx) (hd hy))
    · intro b hb c hc hne
      exact hs b (hd hb) c (hd hc) hne _
        (Nat.lt_succ_of_le ((min_le_left _ _).trans (stop_mono k (hv _ (hd hb)).1.2.1)))
        (Or.inr (min_le_left _ _)) (Or.inr (min_le_right _ _))
    · intro b hb
      obtain ⟨h₁,h₂,h₃,_,h₄⟩ := hv b (hd hb)
      exact ⟨h₁,h₂,h₃,hn _ hb,h₄ (fun hl => (Nat.not_succ_le_self _)
        ((hl.resolve_left (not_not.mpr (hn b hb))).trans (stop_mono k h₁.2.1)))⟩
  by_cases hh : ∀ b ∈ B, neutral (faces Λ) b
  · exact he B Subset.rfl hh
  push Not at hh
  obtain ⟨b,hb,hnb⟩ := hh
  have hn (c : Block) (hc : c ∈ B.erase b) : neutral (faces Λ) c := by
    obtain ⟨hne,hc'⟩ := mem_erase.mp hc
    by_contra hnc
    exact hs c hc' b hb hne _ (Nat.lt_succ_self _) (Or.inl hnc) (Or.inl hnb)
      (near_of_level (hv _ hc').1.1 (hv _ hb).1.1 (hv _ hc').1.2.1 (hv _ hb).1.2.1
        (level_stop _ _))
  have hd : apart b (B.erase b) := fun c hc =>
    hp hb (mem_erase.mp hc).2 (mem_erase.mp hc).1.symm
  exact (insert_erase hb) ▸ trim hn (hv b hb).1 hnb hd (he _ (erase_subset _ _) hn)

theorem separation {w : Core} {w₀ : ℝ} (hw : admissibleCore w₀ w) (hb : 0 < β) (n k : ℕ)
    (ha : ∀ D : Finset Block, packing D → separated k D →
       (∀ b ∈ D, terminal (faces Λ) (β*w₀) k b) → accepts p s h β r (gas D)) :
    accepts p s h β r (fun q => ∏ f ∈ faces Λ, onsite w β (alphabet n) (q f)) := by
  apply initial_comparison hw
  intro B hp hi
  by_contra hn
  have aux (j : ℕ) : ∃ D : Finset Block, packing D ∧ sparse (faces Λ) k j D ∧
      (∀ b ∈ D, valid (faces Λ) (β*w₀) k j b) ∧ paid j D ∧ ¬accepts p s h β r (gas D) := by
    induction j with
    | zero =>
      refine ⟨B,hp,by simp [sparse],fun b h' => initial_valid hw hb (hi b h'),?_,hn⟩
      intro S
      apply le_trans (le_of_eq (sum_eq_zero ?_)) (Nat.zero_le _)
      intro b h'
      obtain ⟨f,_,a,_,rfl⟩ := hi b h'
      simp [debt,point]
    | succ j ih =>
      obtain ⟨D,hD,hs,hv,hc,hbad⟩ := ih
      exact end_round D hD hs hv (hc.start hD hs) hbad
  obtain ⟨D,hD,hs,hv,_,hbad⟩ := aux (stop k (faces Λ) + 1)
  exact hbad (last_round hD hs hv ha)

end Orientation.Joint

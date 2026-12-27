import Orientation.Joint.Fees

/-! The initial family, one replacement, and the transition between radii. -/
noncomputable section
open Real Finset
open scoped Classical
namespace Orientation.Joint

def affordable (F : Finset Face) (u : ℝ) (b : Block) :=
  |b.K| ≤ exp (2 * b.fee - (u-localLoss) * weightSq F b.q)

def valid (F : Finset Face) (u : ℝ) (k j : ℕ) (b : Block) :=
  sound F b ∧ affordable F u b ∧ isolated k b ∧ linked j b.S ∧
    (¬live F k j b → b.fee ≤ 1352 * budget b.S (stop k b.S+1))

variable {F : Finset Face} {b c d : Block} {B : Finset Block} {u : ℝ} {k j : ℕ}

lemma weight_join (hb : sound F b) (hc : sound F c) (hd : Disjoint b.S c.S) (ε : Bool) :
    weightSq F (b.join c ε).q = weightSq F b.q + weightSq F c.q := by
  unfold weightSq
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  by_cases h : f ∈ b.S
  · have he := hc.2.2.1 _ (disjoint_left.mp hd h)
    cases ε <;> simp [Block.join,he]
  · have he := hb.2.2.1 f h
    cases ε <;> simp [Block.join,he,lattice_square]

lemma affordable.keep (h : affordable F u b) : affordable F u b.keep := by
  change |3*b.K| ≤ exp (2*((b.fee+1:ℕ):ℝ) - (u-localLoss)*weightSq F b.q)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  apply (mul_le_mul (show 3 ≤ exp (2:ℝ) by linarith [add_one_le_exp 2]) h
    (abs_nonneg _) (exp_nonneg _)).trans_eq
  rw [← exp_add]
  push_cast
  congr 1
  ring

lemma affordable.join (h : affordable F u b) (g : affordable F u c)
    (hb : sound F b) (hc : sound F c) (hd : Disjoint b.S c.S) (ε : Bool) :
    affordable F u (b.join c ε) := by
  unfold affordable
  rw [weight_join hb hc hd ε]
  simp only [Block.join,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  apply (mul_le_mul (mul_le_mul (show 3 ≤ exp (2:ℝ) by linarith [add_one_le_exp 2]) h
    (abs_nonneg _) (exp_nonneg _)) g (abs_nonneg _) (by positivity)).trans_eq
  rw [← exp_add,← exp_add]
  push_cast
  congr 1
  ring

theorem initial_valid {w : Core} {w₀ β : ℝ} (hw : admissibleCore w₀ w) (hb : 0 < β)
    (hi : initial F w β b) : valid F (β*w₀) k 0 b := by
  obtain ⟨f,hf,a,ha,rfl⟩ := hi
  let b := point f a (localK w β a)
  have hs : sound F b := by
    refine ⟨singleton_nonempty _,singleton_subset_iff.mpr hf,point_tight _ _ _,?_⟩
    intro g hg
    have he : g = f := mem_singleton.mp hg
    simp [b,point,he,ha]
  refine ⟨hs,?_,?_,?_,fun _ => Nat.zero_le _⟩
  · have he : weightSq F b.q = sq (lat a) := by
      unfold weightSq
      rw [sum_eq_single_of_mem f hf]
      · simp [b,point]
      · intro g _ h
        simp [b,point,h]
    change |localK w β a| ≤ exp (2*(↑(0:ℕ):ℝ)-(β*w₀-localLoss)*weightSq F b.q)
    rw [he,abs_of_nonneg (localK_nonneg _ _ _)]
    simpa only [Nat.cast_zero,mul_zero,zero_sub,neg_mul] using localK_bound hw hb ha
  · intro E hE he hn
    obtain ⟨g,hg⟩ := hE
    have hh : g = f := mem_singleton.mp (he hg)
    exact (hn (Subset.antisymm he (singleton_subset_iff.mpr (hh ▸ hg)))).elim
  · intro E _ x hx y hy
    rw [show x = f from mem_singleton.mp hx,show y = f from mem_singleton.mp hy]

lemma valid.move (hb : valid F u k j b) (hc : valid F u k j c) (hd : Disjoint b.S c.S)
    (hl : live F k j b) (hr : live F k j c) (hn : near j b.S c.S)
    (hs : ∀ i, i < j → ¬near i b.S c.S) (hout : Outcome b c d) : valid F u k j d := by
  have hv := hout.live' hb.1 hc.1 hl hr hs
  refine ⟨hout.sound' hb.1 hc.1 hd,?_,?_,?_,fun h => (h hv).elim⟩
  · cases hout with
    | left => exact hb.2.1.keep
    | right => exact hc.2.1.keep
    | join ε => exact hb.2.1.join hc.2.1 hb.1 hc.1 hd ε
  · cases hout with
    | left => exact hb.2.2.1
    | right => exact hc.2.2.1
    | join ε => exact join_isolated hb.1 hc.1 hd hl hr hb.2.2.1 hc.2.2.1 hb.2.2.2.1 hc.2.2.2.1 hn hs ε
  · cases hout with
    | left => exact hb.2.2.2.1
    | right => exact hc.2.2.2.1
    | join ε => exact hb.2.2.2.1.union hc.2.2.2.1 hn

lemma valid.next (h : valid F u k j b) (hp : b.fee ≤ 1352 * budget b.S (j+1)) :
    valid F u k (j+1) b := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1.mono (Nat.le_succ _),fun hn => ?_⟩
  by_cases hl : live F k j b
  · have hh : neutral F b ∧ ¬ j+1 ≤ stop k b.S := by
      unfold live at hn
      simpa only [not_or,not_not] using hn
    have he : j = stop k b.S := by have := hl.resolve_left (not_not.mpr hh.1); omega
    exact he ▸ hp
  exact h.2.2.2.2 hl

lemma sparse.subset {A : Finset Block} (h : sparse F k j B) (ha : A ⊆ B) : sparse F k j A :=
  fun _ hi _ hl => h _ (ha hi) _ (ha hl)

lemma sparse.move (h : sparse F k j (insert b (insert c B)))
    (hb : b ∉ insert c B) (hc : c ∉ B)
    (hl : live F k j b) (hr : live F k j c) (hout : Outcome b c d) :
    sparse F k j (insert d B) := by
  have h₀ : B ⊆ insert b (insert c B) := (subset_insert _ _).trans (subset_insert _ _)
  have hd (e : Block) (he : e ∈ B) (i : ℕ) (hi : i < j) (hx : live F k i e) :
      ¬near i d.S e.S := by
    intro hn
    rcases near_union.mp (hn.mono le_rfl hout.subset Subset.rfl) with h' | h'
    · exact h b (mem_insert_self _ _) e (h₀ he) (fun heq => hb (heq.symm ▸ mem_insert_of_mem he))
        i hi (hl.earlier hi.le) hx h'
    · exact h c (mem_insert_of_mem (mem_insert_self _ _)) e (h₀ he) (fun heq => hc (heq.symm ▸ he))
        i hi (hr.earlier hi.le) hx h'
  intro x hx y hy hne i hi h₁ h₂ hn
  rcases mem_insert.mp hx with hx'|hx' <;> rcases mem_insert.mp hy with hy'|hy'
  · exact hne (hx'.trans hy'.symm)
  · exact hd y hy' i hi h₂ (hx' ▸ hn)
  · exact hd x hx' i hi h₁ (hy' ▸ hn.symm)
  · exact h x (h₀ hx') y (h₀ hy') hne i hi h₁ h₂ hn

end Orientation.Joint

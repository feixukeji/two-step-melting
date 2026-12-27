import Melting.Lower.Moves

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

open Orientation.Joint (sep sep_self sep_comm sep_le sep_tri fits fits_some level fits_level level_le level_mono
  stop stop_mono level_stop near near_union near_self near_of_level linked spaced net number net_subset net_spaced
  le_number number_le number_anti net_covers number_pos tile_count budget total budget_mono budget_le budget_ge
  rectangles level_total innerR outerR annulus good innerSet radii net_far good_count inner_level)
theorem selected_charge {b : Block} {k t : ℕ} (hi : isolated k b)
    (ht : 12*t+10 ≤ level b.S) {p : Face} (hp : p ∈ good b.S k t) :
    ∑ f ∈ innerSet b.S t p, b.q f ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
  let E := innerSet b.S t p
  have hn : E.Nonempty := ⟨p,mem_filter.mpr ⟨net_subset _ _ h₁,by simp⟩⟩
  have he : level E ≤ 12*t+1 := inner_level _ _ _
  have hne : E ≠ b.S := fun h => by rw [h] at he; omega
  intro hz
  obtain ⟨x,hx,y,hy,hxy⟩ := hi E hn (filter_subset _ _) hne hz
  have hu : stop k E ≤ k+18*t+1 := by unfold stop; omega
  have hr : 2 * 2^(k+18*t+1) ≤ outerR k t := by
    rw [outerR,show k+18*t+8 = k+18*t+1+7 by omega,pow_add 2 (k+18*t+1) 7]
    omega
  have hx' : sep p x ≤ innerR t := (mem_filter.mp hx).2
  have ht' : sep p y ≤ outerR k t := by
    have := hxy.trans (Nat.pow_le_pow_right (by decide) hu)
    have := radii k t
    have := sep_tri p x y
    omega
  exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,h₂ y (mem_sdiff.mp hy).1 ht'⟩)


variable [d₀ : Regime]
section


def affordable (F : Finset Face) (u : ℝ) (b : Block) :=
  (∀ f, Allowed (b.q f)) ∧ |b.K| ≤ exp (2 * b.fee - (u-loss) * weightSq F b.q)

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
    cases ε <;> simp [Block.join,he,mass_neg]

lemma affordable.keep (h : affordable F u b) : affordable F u b.keep := by
  refine ⟨h.1,?_⟩
  have hh := h.2
  change |3*b.K| ≤ exp (2*((b.fee+1:ℕ):ℝ) - (u-loss)*weightSq F b.q)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  apply (mul_le_mul (show 3 ≤ exp (2:ℝ) by linarith [add_one_le_exp 2]) hh
    (abs_nonneg _) (exp_nonneg _)).trans_eq
  rw [← exp_add]
  push_cast
  congr 1
  ring

lemma affordable.join (h : affordable F u b) (g : affordable F u c)
    (hb : sound F b) (hc : sound F c) (hd : Disjoint b.S c.S) (ε : Bool) :
    affordable F u (b.join c ε) := by
  refine ⟨?_,?_⟩
  · intro f he
    cases ε <;> simp [Block.join,h.1 f he,g.1 f he]
  rw [weight_join hb hc hd ε]
  simp only [Block.join,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  apply (mul_le_mul (mul_le_mul (show 3 ≤ exp (2:ℝ) by linarith [add_one_le_exp 2]) h.2
    (abs_nonneg _) (exp_nonneg _)) g.2 (abs_nonneg _) (by positivity)).trans_eq
  rw [← exp_add,← exp_add]
  push_cast
  congr 1
  ring

theorem initial_valid {K D : ℝ} (hu : u ≤ K) (hd : u ≤ D)
    (hi : initial F K D b) : valid F u k 0 b := by
  obtain ⟨f,hf,a,ha,hh,rfl⟩ := hi
  let b := point f a (coeff K D f a)
  have hs : sound F b := by
    refine ⟨singleton_nonempty _,singleton_subset_iff.mpr hf,point_tight _ _ _,?_⟩
    intro g hg
    have he : g = f := mem_singleton.mp hg
    simp [b,point,he,ha]
  refine ⟨hs,?_,?_,?_,fun _ => Nat.zero_le _⟩
  · refine ⟨?_,?_⟩
    · intro g he
      by_cases hg : g = f <;> simp [point,hg,hh he]
    have he : weightSq F b.q = mass f a := by
      unfold weightSq
      rw [sum_eq_single_of_mem f hf]
      · simp [b,point]
      · intro g _ h
        simp [b,point,h]
    change |coeff K D f a| ≤ exp (2*(↑(0:ℕ):ℝ)-(u-loss)*weightSq F b.q)
    rw [he]
    simpa only [Nat.cast_zero,mul_zero,zero_sub,neg_mul] using coeff_bound hu hd f ha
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

omit d₀ in
lemma sparse.subset {A : Finset Block} (h : sparse F k j B) (ha : A ⊆ B) : sparse F k j A :=
  fun _ hi _ hl => h _ (ha hi) _ (ha hl)

omit d₀ in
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


end
section


def terminal (F : Finset Face) (u : ℝ) (k : ℕ) (b : Block) :=
  sound F b ∧ affordable F u b ∧ isolated k b ∧ neutral F b ∧
    b.fee ≤ 1352 * budget b.S (stop k b.S+1)

variable {F : Finset Face} {N : ℕ} {p : Frame F N} {r u : ℝ} {k j : ℕ}

private theorem end_round (B : Finset Block) (hp : packing B) (hs : sparse F k j B)
    (hv : ∀ b ∈ B, valid F u k j b) (hc : paying F k j B) (hn : ¬accepts p r (gas B)) :
    ∃ D : Finset Block, packing D ∧ sparse F k (j+1) D ∧
      (∀ d ∈ D, valid F u k (j+1) d) ∧ paid (j+1) D ∧ ¬accepts p r (gas D) := by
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
  have hex : ∃ d, Outcome b c d ∧ ¬accepts p r (gas (insert d R)) := by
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
    (hs : sparse F k (stop k F+1) B)
    (hv : ∀ b ∈ B, valid F u k (stop k F+1) b)
    (ha : ∀ D : Finset Block, packing D → separated k D →
       (∀ b ∈ D, terminal F u k b) → accepts p r (gas D)) :
    accepts p r (gas B) := by
  have he (D : Finset Block) (hd : D ⊆ B) (hn : ∀ b ∈ D, neutral F b) :
      accepts p r (gas D) := by
    apply ha D (fun _ hx _ hy => hp (hd hx) (hd hy))
    · intro b hb c hc hne
      exact hs b (hd hb) c (hd hc) hne _
        (Nat.lt_succ_of_le ((min_le_left _ _).trans (stop_mono k (hv _ (hd hb)).1.2.1)))
        (Or.inr (min_le_left _ _)) (Or.inr (min_le_right _ _))
    · intro b hb
      obtain ⟨h₁,h₂,h₃,_,h₄⟩ := hv b (hd hb)
      exact ⟨h₁,h₂,h₃,hn _ hb,h₄ (fun hl => (Nat.not_succ_le_self _)
        ((hl.resolve_left (not_not.mpr (hn b hb))).trans (stop_mono k h₁.2.1)))⟩
  by_cases hh : ∀ b ∈ B, neutral F b
  · exact he B Subset.rfl hh
  push Not at hh
  obtain ⟨b,hb,hnb⟩ := hh
  have hn (c : Block) (hc : c ∈ B.erase b) : neutral F c := by
    obtain ⟨hne,hc'⟩ := mem_erase.mp hc
    by_contra hnc
    exact hs c hc' b hb hne _ (Nat.lt_succ_self _) (Or.inl hnc) (Or.inl hnb)
      (near_of_level (hv _ hc').1.1 (hv _ hb).1.1 (hv _ hc').1.2.1 (hv _ hb).1.2.1
        (level_stop _ _))
  have hd : apart b (B.erase b) := fun c hc =>
    hp hb (mem_erase.mp hc).2 (mem_erase.mp hc).1.symm
  exact (insert_erase hb) ▸ trim hn (hv b hb).1 hnb hd (he _ (erase_subset _ _) hn)

theorem separation {K D : ℝ} (hu : u ≤ K) (hd : u ≤ D) (k : ℕ)
    (ha : ∀ D : Finset Block, packing D → separated k D →
       (∀ b ∈ D, terminal F u k b) → accepts p r (gas D)) :
    accepts p r (fun q => ∏ f ∈ F, exp (-penalty K D f (q f))) := by
  apply initial_comparison
  intro B hp hi
  by_contra hn
  have aux (j : ℕ) : ∃ D : Finset Block, packing D ∧ sparse F k j D ∧
      (∀ b ∈ D, valid F u k j b) ∧ paid j D ∧ ¬accepts p r (gas D) := by
    induction j with
    | zero =>
      refine ⟨B,hp,by simp [sparse],fun b h' => initial_valid hu hd (hi b h'),?_,hn⟩
      intro S
      apply le_trans (le_of_eq (sum_eq_zero ?_)) (Nat.zero_le _)
      intro b h'
      obtain ⟨f,_,a,_,_,rfl⟩ := hi b h'
      simp [debt,point]
    | succ j ih =>
      obtain ⟨D,hD,hs,hv,hc,hbad⟩ := ih
      exact end_round D hD hs hv (hc.start hD hs) hbad
  obtain ⟨D,hD,hs,hv,_,hbad⟩ := aux (stop k F + 1)
  exact hbad (last_round hD hs hv ha)


end
def selected (S : Finset Face) (k : ℕ) :=
  (range (level S / 12) \ range d₀.shift).sigma (good S k)
def count (k : ℕ) (b : Block) := (selected b.S k).card

omit d₀ in
private lemma outer_sum (S : Finset Face) (k n : ℕ) :
    budget S (k+10+18*n) ≤ budget S (k+10) +
      18 * ∑ t ∈ range n, number S (k+18*t+10) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,← add_assoc,sum_range_succ,mul_add,← add_assoc]
    apply (rectangles S _ 18).2.trans
    rw [show k+18*n+10 = k+10+18*n by omega]
    exact Nat.add_le_add_right ih _

omit d₀ in
private lemma inner_sum (S : Finset Face) (n : ℕ) :
    12 * ∑ t ∈ range n, number S (12*t) ≤ 12 * S.card + budget S (12*n) := by
  have aux (m : ℕ) : 12 * ∑ t ∈ range (m+1), number S (12*t) ≤
      12 * S.card + budget S (12*m) := by
    induction m with
    | zero => simpa [budget] using Nat.mul_le_mul_left 12 (number_le S 0)
    | succ m ih =>
      rw [sum_range_succ,mul_add,Nat.mul_succ]
      have h := (rectangles S (12*m) 12).1
      omega
  exact (Nat.mul_le_mul_left 12 (sum_le_sum_of_subset (range_mono (Nat.le_succ n)))).trans
    (aux n)

theorem count_tests (S : Finset Face) (k : ℕ) :
    total k S ≤ (4*k+72*d₀.shift+5000) * S.card + 72 * (selected S k).card := by
  let n := level S / 12
  let L := total k S
  let M := (selected S k).card
  let I := ∑ t ∈ range n, number S (12*t)
  let O := ∑ t ∈ range n, number S (k+18*t+10)
  have hm : 2*O ≤ M + d₀.shift * S.card + I := by
    let g := fun t => (good S k t).card
    have hx : ∑ t ∈ range n, g t ≤ M + d₀.shift * S.card := by
      rw [← sdiff_union_inter (range n) (range d₀.shift), sum_union (disjoint_sdiff_inter _ _)]
      apply Nat.add_le_add
      · unfold M selected; rw [card_sigma]
      · apply (sum_le_sum_of_subset inter_subset_right).trans
        simpa using (sum_le_sum (s := range d₀.shift) (f := g) (g := fun _ => S.card)
          (fun t _ => card_le_card ((filter_subset _ _).trans (net_subset _ _))))
    apply le_trans _ (Nat.add_le_add_right hx _)
    unfold O I
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun t _ => good_count S k t
  have hi : 12*I ≤ 12*S.card + L := by
    apply (inner_sum S n).trans
    exact Nat.add_le_add_left (budget_mono S (by unfold stop n; omega)) _
  have ho : L ≤ (k+28)*S.card + 18*O := by
    have ht : stop k S+1 ≤ k+10+18*n+18 := by unfold stop n; omega
    apply (budget_mono S ht).trans
    apply (rectangles S _ 18).2.trans
    have hu : budget S (k+10+18*n) ≤ budget S (k+10)+18*O := outer_sum S k n
    have h₁ := budget_le S (k+10)
    have h₂ := number_le S (k+10+18*n)
    rw [add_mul] at h₁ ⊢
    omega
  change L ≤ (4*k+72*d₀.shift+5000)*S.card+72*M
  rw [add_mul] at ho
  nlinarith only [hi,ho,hm,Nat.zero_le (d₀.shift*S.card),Nat.zero_le M,Nat.zero_le S.card]

lemma card_weight {F : Finset Face} {b : Block} (h : sound F b) :
    (b.S.card:ℝ) ≤ weightSq F b.q := by
  calc
    _ = ∑ _ ∈ b.S, (1:ℝ) := by simp
    _ ≤ ∑ f ∈ b.S, mass f (b.q f) := sum_le_sum fun f hf => mass_gap f (h.2.2.2 f hf)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg h.2.1 fun _ _ _ => mass_nonneg _ _


theorem terminal_bounds {F : Finset Face} {u : ℝ} {k : ℕ} {b : Block} (h : terminal F u k b) :
    (total k b.S:ℝ) ≤ (4*k+72*d₀.shift+5000) * weightSq F b.q + 72*count k b ∧
    |b.K| ≤ Real.exp (2704 * total k b.S - (u-loss) * weightSq F b.q) := by
  constructor
  · apply (Nat.cast_le.mpr (count_tests b.S k)).trans
    push_cast
    exact add_le_add_left (mul_le_mul_of_nonneg_left (card_weight h.1) (by positivity)) _
  · apply h.2.1.2.trans
    apply Real.exp_le_exp.mpr
    have hf : (b.fee:ℝ) ≤ 1352*(total k b.S:ℝ) := by exact_mod_cast h.2.2.2.2
    linarith only [hf]
end Melting.Lower

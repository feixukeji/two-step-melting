import Melting.Lower.Initial

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

open Orientation.Joint (sep sep_self sep_comm sep_le sep_tri fits fits_some level fits_level level_le level_mono
  stop stop_mono level_stop near near_union near_self near_of_level linked spaced net number net_subset net_spaced
  le_number number_le number_anti net_covers number_pos tile_count budget total budget_mono budget_le budget_ge
  rectangles level_total innerR outerR annulus good innerSet radii net_far good_count inner_level)


def sound (F : Finset Face) (b : Block) :=
  b.S.Nonempty ∧ b.S ⊆ F ∧ tight b ∧ ∀ f ∈ b.S, b.q f ≠ 0

def neutral (F : Finset Face) (b : Block) := ∑ f ∈ F, b.q f = 0

inductive Outcome (b c : Block) : Block → Prop where
  | left : Outcome b c b.keep
  | right : Outcome b c c.keep
  | join (ε : Bool) : Outcome b c (b.join c ε)

variable {b c d : Block} {B : Finset Block} {F : Finset Face}

lemma join_sound (hb : sound F b) (hc : sound F c) (hd : Disjoint b.S c.S) (ε : Bool) :
    sound F (b.join c ε) := by
  refine ⟨hb.1.mono subset_union_left,union_subset hb.2.1 hc.2.1,?_,?_⟩
  · intro f hf
    obtain ⟨h₁,h₂⟩ := not_or.mp (mt mem_union.mpr hf)
    cases ε <;> simp [Block.join,hb.2.2.1 f h₁,hc.2.2.1 f h₂]
  · intro f hf
    rcases mem_union.mp hf with h|h
    · have he := hc.2.2.1 f (disjoint_left.mp hd h)
      cases ε <;> simp [Block.join,he,hb.2.2.2 f h]
    · have he := hb.2.2.1 f (disjoint_right.mp hd h)
      cases ε <;> simp [Block.join,he,hc.2.2.2 f h]

lemma Outcome.sound' (h : Outcome b c d) (hb : sound F b) (hc : sound F c)
    (hd : Disjoint b.S c.S) : sound F d := by
  cases h with
  | left => exact hb
  | right => exact hc
  | join ε => exact join_sound hb hc hd ε

lemma Outcome.subset (h : Outcome b c d) : d.S ⊆ b.S ∪ c.S := by
  cases h with
  | left => exact subset_union_left
  | right => exact subset_union_right
  | join ε => exact Subset.rfl

lemma Outcome.apart' (h : Outcome b c d) (hb : apart b B) (hc : apart c B) :
    apart d B := fun i hi => Disjoint.mono_left h.subset
      (disjoint_union_left.mpr ⟨hb i hi,hc i hi⟩)

lemma apart.fresh (h : apart b B) (hb : b.S.Nonempty) : b ∉ B := by
  intro hh
  exact hb.ne_empty (disjoint_self.mp (h b hh))

section
variable [d₀ : Regime] {N : ℕ} {p : Frame F N} {r : ℝ}

theorem expand_pair (hb : sound F b) (hc : sound F c) (hd : Disjoint b.S c.S)
    (h₁ : apart b B) (h₂ : apart c B)
    (ha : ∀ d, Outcome b c d → accepts p r (gas (insert d B))) :
    accepts p r (gas (insert b (insert c B))) := by
  have hh : apart b (insert c B) := by
    intro i hi
    rcases mem_insert.mp hi with h'|h'
    · rw [h']; exact hd
    · exact h₁ i h'
  have ht (d) (ho : Outcome b c d) : accepts p r (act d (gas B)) := by
    have hs := ho.sound' hb hc hd
    have hu := ho.apart' h₁ h₂
    rw [← gas_insert hs.2.2.1 hu (hu.fresh hs.1)]
    exact ha d ho
  rw [gas_insert hb.2.2.1 hh (hh.fresh hb.1),gas_insert hc.2.2.1 h₂ (h₂.fresh hc.1),
    Block.convex]
  exact ((ht _ .left).scale (by norm_num)).add ((ht _ .right).scale (by norm_num)) |>.add
    (((ht _ (.join true)).add (ht _ (.join false))).scale (by norm_num))

omit d₀ in
lemma gas_neutral (hB : ∀ b ∈ B, neutral F b) (q : Charges) (hq : gas B q ≠ 0) :
    ∑ f ∈ F, q f = 0 := by
  rw [gas_eq] at hq
  obtain ⟨c,he,_⟩ := product_cases _ _ _ _ hq
  rw [he]
  simp only [Finset.sum_apply,Pi.smul_apply]
  rw [sum_comm]
  apply sum_eq_zero
  intro b _
  rw [← Finset.smul_sum,show ∑ f ∈ F, b.val.q f = 0 from hB b.val b.property,smul_zero]

lemma trim (hB : ∀ c ∈ B, neutral F c) (hb : sound F b)
    (hn : ¬neutral F b) (hd : apart b B) (ha : accepts p r (gas B)) :
    accepts p r (gas (insert b B)) := by
  rw [gas_insert hb.2.2.1 hd (hd.fresh hb.1)]
  apply ha.congr
  intro i j
  have h₁ : gas B ((p.q i - p.q j) - b.q) = 0 := by
    by_contra h
    have hh := gas_neutral hB _ h
    simp only [Pi.sub_apply,sum_sub_distrib,p.total,sub_zero,zero_sub,neg_eq_zero] at hh
    exact hn hh
  have h₂ : gas B ((p.q i - p.q j) + b.q) = 0 := by
    by_contra h
    have hh := gas_neutral hB _ h
    simp only [Pi.add_apply,Pi.sub_apply,sum_add_distrib,sum_sub_distrib,p.total,sub_zero,zero_add] at hh
    exact hn hh
  simp [act,h₁,h₂]


end
section
variable {k j : ℕ}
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


end
section
variable {S E : Finset Face} {i j k : ℕ}
lemma live.earlier (h : live F k j b) (hij : i ≤ j) : live F k i b :=
  h.imp_right fun h' => hij.trans h'

lemma sound.sum (hs : sound F b) : ∑ f ∈ b.S, b.q f = ∑ f ∈ F, b.q f :=
  sum_subset hs.2.1 fun f _ hf => hs.2.2.1 f hf

private lemma side_cut (hb : sound F b) (hl : live F k j b) (hi : isolated k b)
    (he : E.Nonempty) (hs : E ⊆ b.S) (hn : ∑ f ∈ E, b.q f = 0)
    (hj : stop k E < j) (hu : b.S ⊆ S) : near (stop k E) E (S \ E) := by
  by_cases hh : E = b.S
  · subst E
    exact False.elim ((hl.resolve_right hj.not_ge) (hb.sum.symm.trans hn))
  exact (hi E he hs hh hn).mono le_rfl Subset.rfl (sdiff_subset_sdiff hu Subset.rfl)

lemma join_isolated (hb : sound F b) (hc : sound F c) (hd : Disjoint b.S c.S)
    (hl : live F k j b) (hr : live F k j c) (hi : isolated k b) (hi' : isolated k c)
    (hb' : linked j b.S) (hc' : linked j c.S) (hn : near j b.S c.S)
    (hprev : ∀ i, i < j → ¬near i b.S c.S) (ε : Bool) :
    isolated k (b.join c ε) := by
  intro E he hs hp hq
  change E ⊆ b.S ∪ c.S at hs
  change near _ E ((b.S ∪ c.S) \ E)
  by_cases ht : j ≤ stop k E
  · exact ((hb'.union hc' hn).cut he hs hp).mono ht Subset.rfl Subset.rfl
  have hj := lt_of_not_ge ht
  by_cases h₁ : E ⊆ b.S
  · apply side_cut hb hl hi he h₁ _ hj subset_union_left
    refine (sum_congr rfl (g := (b.join c ε).q) ?_).trans hq
    intro f hf
    have hz := hc.2.2.1 _ (disjoint_left.mp hd (h₁ hf))
    cases ε <;> simp [Block.join,hz]
  have h₂ : E ⊆ c.S := by
    obtain ⟨x,hx,hx'⟩ := not_subset.mp h₁
    have hx'' := (mem_union.mp (hs hx)).resolve_left hx'
    intro y hy
    apply (mem_union.mp (hs hy)).resolve_left
    intro hy'
    exact hprev _ hj ⟨y,hy',x,hx'',(fits_level E _ hy _ hx).trans
      (Nat.pow_le_pow_right (by decide) (level_stop _ _))⟩
  apply side_cut hc hr hi' he h₂ _ hj subset_union_right
  have hz (f : Face) (hf : f ∈ E) : b.q f = 0 := hb.2.2.1 _ (disjoint_right.mp hd (h₂ hf))
  cases ε
  · rw [← neg_eq_zero,← sum_neg_distrib]
    refine (sum_congr rfl (g := (b.join c false).q) ?_).trans hq
    exact fun f hf => by simp [Block.join,hz f hf]
  · refine (sum_congr rfl (g := (b.join c true).q) ?_).trans hq
    exact fun f hf => by simp [Block.join,hz f hf]


end
theorem near_count {B : Finset Block} (hp : packing B) (F S : Finset Face) (k j : ℕ)
    (hs : sparse F k j B) (hl : ∀ b ∈ B, live F k j b) (hn : ∀ b ∈ B, near j b.S S) :
    B.card ≤ 1352 * number S j := by
  have hh (b : Block) (hb : b ∈ B) : ∃ f ∈ b.S, ∃ g ∈ net S j, sep f g ≤ 2*2^j := by
    obtain ⟨f,hf,x,hx,he⟩ := hn b hb
    obtain ⟨g,hg,hd⟩ := net_covers hx j
    exact ⟨f,hf,g,hg,(sep_tri f x g).trans (by omega)⟩
  choose! p h₁ h₂ using hh
  let r := (2^j:ℕ)/2
  have hd (b : Block) (hb : b ∈ B) (c : Block) (hc : c ∈ B) (hne : b ≠ c)
      (heq : (p b).2 = (p c).2) : r < sep (p b) (p c) := by
    by_contra! ht
    cases j with
    | zero =>
      have he : p b = p c := by
        simp only [r,pow_zero,sep,boxDist,abs_eq_max_neg] at ht
        exact Prod.ext (Prod.ext (by omega) (by omega)) heq
      exact disjoint_left.mp (hp hb hc hne) (h₁ b hb) (he.symm ▸ h₁ c hc)
    | succ j =>
      apply hs b hb c hc hne j (by omega) ((hl b hb).earlier (by omega)) ((hl c hc).earlier (by omega))
      exact ⟨p b,h₁ b hb,p c,h₁ c hc,by simpa [r,pow_succ] using ht⟩
  have h := tile_count B p (net S j) r (2*2^j) hd h₂
  have hb : 4*(2*2^j+r)+1 ≤ 26*(r+1) := by unfold r; omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (r+1)^2 by positivity)
  apply h.trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left hb 2))).trans_eq
  unfold number
  ring


def debt (S : Finset Face) (b : Block) := if b.S ⊆ S then b.fee else 0
def closeBy (F S : Finset Face) (k j : ℕ) (b : Block) := live F k j b ∧ near j b.S S
def potential (F S : Finset Face) (k j : ℕ) (b : Block) :=
  debt S b + if closeBy F S k j b then 1 else 0

def paid (j : ℕ) (B : Finset Block) :=
  ∀ S, ∑ b ∈ B, debt S b ≤ 1352 * budget S j
def paying (F : Finset Face) (k j : ℕ) (B : Finset Block) :=
  ∀ S, ∑ b ∈ B, potential F S k j b ≤ 1352 * budget S (j+1)

variable {S : Finset Face} {k j : ℕ}

lemma paid.start (h : paid j B) (hp : packing B) (hs : sparse F k j B) :
    paying F k j B := by
  intro S
  let A := B.filter (closeBy F S k j)
  have hsub : A ⊆ B := filter_subset _ _
  have ha : packing A := fun _ hx _ hy => hp (hsub hx) (hsub hy)
  have hs' : sparse F k j A := fun _ hx _ hy => hs _ (hsub hx) _ (hsub hy)
  have hn := near_count ha F S k j hs' (fun _ h' => (mem_filter.mp h').2.1)
    (fun _ h' => (mem_filter.mp h').2.2)
  have he : ∑ b ∈ B, potential F S k j b = (∑ b ∈ B, debt S b) + A.card := by
    simp [potential,A,sum_add_distrib]
  rw [he,budget,sum_range_succ,mul_add]
  exact Nat.add_le_add (h S) hn

lemma paying.finish (h : paying F k j B) : paid (j+1) B := by
  intro S
  exact (sum_le_sum (fun _ _ => Nat.le_add_right _ _)).trans (h S)

lemma paid.member (h : paid j B) (hb : b ∈ B) :
    b.fee ≤ 1352 * budget b.S j := by
  have hh := single_le_sum (f := debt b.S) (fun _ _ => Nat.zero_le _) hb
  rw [show debt b.S b = b.fee by simp [debt]] at hh
  exact hh.trans (h _)

lemma Outcome.debt (hd : Outcome b c d) (S : Finset Face) :
    Lower.debt S d ≤ Lower.debt S b + Lower.debt S c + 1 := by
  cases hd <;> by_cases h₁ : b.S ⊆ S <;> by_cases h₂ : c.S ⊆ S <;>
    simp [Lower.debt,Block.keep,Block.join,union_subset_iff,h₁,h₂]

lemma potential_move (hb : sound F b) (hc : sound F c) (hl : live F k j b)
    (hr : live F k j c) (hn : near j b.S c.S) (hd : Outcome b c d) (S : Finset Face) :
    potential F S k j d ≤ potential F S k j b + potential F S k j c := by
  by_cases hs : d.S ⊆ S
  · have hh : near j b.S S ∧ near j c.S S := by
      have h₁ (h' : b.S ⊆ S) : near j b.S S ∧ near j c.S S :=
        ⟨(near_self hb.1 j).mono le_rfl Subset.rfl h',hn.symm.mono le_rfl Subset.rfl h'⟩
      have h₂ (h' : c.S ⊆ S) : near j b.S S ∧ near j c.S S :=
        ⟨hn.mono le_rfl Subset.rfl h',(near_self hc.1 j).mono le_rfl Subset.rfl h'⟩
      cases hd with
      | left => exact h₁ hs
      | right => exact h₂ hs
      | join ε => exact h₁ (subset_union_left.trans hs)
    have h₁ : closeBy F S k j b := ⟨hl,hh.1⟩
    have h₂ : closeBy F S k j c := ⟨hr,hh.2⟩
    have hh' := hd.debt S
    simp only [potential,h₁,h₂,↓reduceIte]
    split <;> omega
  · have he : debt S d = 0 := by simp [debt,hs]
    simp only [potential,he,zero_add]
    split
    next h =>
      rcases near_union.mp (h.2.mono le_rfl hd.subset Subset.rfl) with h'|h'
      · have hh : closeBy F S k j b := ⟨hl,h'⟩
        simp only [hh,↓reduceIte]
        omega
      · have hh : closeBy F S k j c := ⟨hr,h'⟩
        simp only [hh,↓reduceIte]
        omega
    · exact Nat.zero_le _

theorem paying.move (hp : paying F k j (insert b (insert c B)))
    (hb : sound F b) (hc : sound F c) (hl : live F k j b) (hr : live F k j c)
    (hn : near j b.S c.S) (hd : Outcome b c d) (hb' : b ∉ insert c B)
    (hc' : c ∉ B) (hd' : d ∉ B) : paying F k j (insert d B) := by
  intro S
  have hh := hp S
  rw [sum_insert hb',sum_insert hc'] at hh
  rw [sum_insert hd']
  exact (Nat.add_le_add_right (potential_move hb hc hl hr hn hd S) _).trans (by rwa [add_assoc])

lemma Outcome.live' (h : Outcome b c d) (hb : sound F b) (hc : sound F c)
    (hl : live F k j b) (hr : live F k j c) (hs : ∀ i, i < j → ¬near i b.S c.S) :
    live F k j d := by
  cases h with
  | left => exact hl
  | right => exact hr
  | join ε =>
    right
    apply le_trans _ (level_stop _ _)
    by_contra! ht
    exact hs _ ht (near_of_level hb.1 hc.1 subset_union_left subset_union_right le_rfl)
end Melting.Lower

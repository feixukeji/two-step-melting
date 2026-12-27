import Melting.Upper.Modulo

/-! A box containing every fine edge of a subdivided hexagon. An unused
margin of four coarse lengths accommodates all parity conventions. -/
noncomputable section
open Orientation Real Finset
namespace Melting.Upper.Block

def near (r : ℤ) (x : T) := |x.1| ≤ r ∧ |x.2| ≤ r

lemma near_base {r : ℤ} {x : T} (h : near r (baseCell x)) : near (2*r+1) x := by
  simp only [near,baseCell,abs_le] at *
  omega

lemma near_step {r : ℤ} {x : T} (h : near r x ∨ near r (x+a) ∨ near r (x+b)) :
    near (r+1) x := by
  simp [near,a,b,abs_le] at *
  omega

lemma near_mono {r s : ℤ} {x : T} (h : near r x) (hr : r ≤ s) : near s x :=
  ⟨h.1.trans hr,h.2.trans hr⟩

lemma near_tail {r : ℤ} {i : Edge} (h : near r i.1) :
    near (r+1) (tail i) ∧ near (r+1) (head i) := by
  obtain ⟨x,j⟩ := i
  fin_cases j <;> simp [near,a,b,abs_le,tail,head] at * <;> omega

lemma double_support {r : ℤ} {X : Edge → V} {Q : Face → Fin 4 → V}
    (hx : ∀ e, X e ≠ 0 → near r e.1) (hq : ∀ f i, Q f i ≠ 0 → near r f.1) :
    ∀ e, double X Q e ≠ 0 → near (2*r+3) e.1 := by
  intro e he
  rw [show 2*r+3 = 2*(r+1)+1 by ring]
  apply near_base
  apply near_step
  by_contra! hn
  let y := baseCell e.1
  have h₀ : ∀ j, X (y,j) = 0 := fun j => by_contra fun h => hn.1 (hx _ h)
  have h₁ : X (y+a,1) = 0 := by_contra fun h => hn.2.1 (hx _ h)
  have h₂ : X (y+b,0) = 0 := by_contra fun h => hn.2.2 (hx _ h)
  have hh (b : Bool) (i) : Q (y,b) i = 0 := by_contra fun h => hn.1 (hq _ _ h)
  apply he
  change pieces X Q y _ _ = 0
  simp [pieces,h₀,h₁,h₂,hh,half]

lemma subdivide_support {d : ℕ} {r : ℤ} {X : Edge → V} {Q : Charges d}
    (hx : ∀ e, X e ≠ 0 → near r e.1) (hq : ∀ f i, Q f i ≠ 0 → near r f.1) :
    ∀ e, subdivide d X Q e ≠ 0 → near ((2:ℤ)^d * (r+3)-3) e.1 := by
  induction d generalizing X r with
  | zero => simpa [subdivide] using hx
  | succ d ih =>
    have h₁ (f) (i) (h : branch Q f i ≠ 0) : near r f.1 := by
      by_contra hn
      exact h (sum_eq_zero fun j _ => by_contra fun h => hn (hq _ _ h))
    have h₂ (f) (i) (h : refined Q f i ≠ 0) : near (2*r+3) f.1 := by
      apply near_mono (near_base (r := r) ?_) (by omega)
      rw [← parent_base]
      exact hq _ _ h
    rw [subdivide,pow_succ,show (2:ℤ)^d*2*(r+3)-3 = 2^d*(2*r+3+3)-3 by ring]
    exact ih (double_support hx h₁) h₂

variable {m n d : ℕ}

lemma edge_anchor (i : Edge) (hi : i ∈ edges (hex m)) : near (m:ℤ) i.1 := by
  obtain ⟨x,j⟩ := i
  rw [edge_mem_iff] at hi
  fin_cases j <;> simp [near,tail,head,hex_mem,a,b,abs_le,abs_lt] at * <;> omega

lemma face_anchor (f : Face) (hf : f ∈ faces (hex m)) : near (m:ℤ) f.1 := by
  obtain ⟨x,c⟩ := f
  cases c
  · rw [face_down] at hf
    simp [near,hex_mem,a,b,abs_le,abs_lt] at *; omega
  · rw [face_up] at hf
    simp [near,hex_mem,a,b,abs_le,abs_lt] at *; omega

lemma anchor (e : Leaves d ≃ Fin (n+1)) (X : Data (hex m) n) (i : Edge)
    (hi : sectionField _ e X i ≠ 0) :
    near ((2:ℤ)^d*(m+3:ℤ)-3) i.1 := by
  have h₁ (j) (h : extendB (hex m) X.1 j ≠ 0) : near m j.1 :=
    edge_anchor _ (by_contra fun hn => h (inactive _ _ hn))
  have h₂ (f) (k) (h : allocation _ e X f k ≠ 0) : near m f.1 := by
    apply face_anchor
    by_contra hn
    simp [allocation,hn] at h
  exact subdivide_support h₁ h₂ i hi

def back (x : T) (i : Edge) : Edge := (i.1-x,i.2)
def front (x : T) (i : Edge) : Edge := (i.1+x,i.2)
def move (x : T) (X : Edge → V) := fun i => X (back x i)
@[simp] lemma back_front (x : T) (i : Edge) : back x (front x i) = i := by simp [back,front]
@[simp] lemma front_back (x : T) (i : Edge) : front x (back x i) = i := by simp [back,front]

lemma back_tail (x : T) (i : Edge) : tail (back x i) = tail i - x := by
  by_cases hi : i.2 = 2 <;> simp [tail,back,hi]; abel
lemma back_head (x : T) (i : Edge) : head (back x i) = head i - x := by
  by_cases hi : i.2 = 0 <;> simp [head,back,hi] <;> abel
lemma back_dir (x : T) (i : Edge) : dir (back x i) = dir i := by
  rw [dir,dir,back_tail,back_head,sub_sub_sub_cancel_right]

lemma near_radius {r : ℤ} {x y : T} (h : near r (y-x)) : radius x y ≤ 2*(r:ℝ) := by
  apply (radius_box x y).trans
  have hh : boxDist x y ≤ r := max_le h.1 h.2
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by norm_num)

variable {x y : T} {δ : ℝ} {Λ : Region}
lemma room (hd : Valid δ) (hm : 10 ≤ m) (hs : m = side (2^d) δ (radius x y)) :
    2*((2:ℝ)^d*(m+3:ℝ)-2) < δ*radius x y := by
  have hr : 0 ≤ radius x y := Real.sqrt_nonneg _
  have hδ := hd.1
  have hf : (m:ℝ) ≤ δ*radius x y/(3*(2:ℝ)^d) := by
    rw [hs,side]
    push_cast
    exact Nat.floor_le (by positivity)
  rw [le_div_iff₀ (by positivity)] at hf
  have hm' : 10 ≤ (m:ℝ) := by exact_mod_cast hm
  linarith only [hf,mul_le_mul_of_nonneg_left hm' (show 0 ≤ (2:ℝ)^d by positivity),
    show 0 < (2:ℝ)^d by positivity]

lemma section_inside (e : Leaves d ≃ Fin (n+1)) (X : Data (hex m) n)
    (hd : Valid δ) (hb : Bulk δ Λ x y) (hm : 10 ≤ m) (hs : m = side (2^d) δ (radius x y))
    (i : Edge) (hi : move x (sectionField _ e X) i ≠ 0) :
    i ∈ edges Λ ∧ i ∉ starEdges y := by
  obtain ⟨ht,hh⟩ := near_tail (anchor e X (back x i) hi)
  rw [back_tail] at ht
  rw [back_head] at hh
  have hr := room hd hm hs
  have h₁ : radius x (tail i) < δ*radius x y := by
    apply (near_radius ht).trans_lt; push_cast; linarith
  have h₂ : radius x (head i) < δ*radius x y := by
    apply (near_radius hh).trans_lt; push_cast; linarith
  rw [edge_mem_iff,star_end]
  refine ⟨.inl (by_contra fun hn => h₁.not_ge (hb.2.2.1 _ hn)),?_⟩
  have hle := mul_le_of_le_one_left (show 0 ≤ radius x y from (by linarith [hb.2.1])) hd.2
  rintro (h|h)
  · exact h₁.not_ge (by rwa [← h])
  · exact h₂.not_ge (by rwa [← h])

end Melting.Upper.Block

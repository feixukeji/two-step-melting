import Melting.Lower.Airy

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

open Orientation.Joint (steps steps_box nearby decay weighted_boxes dot_length length_add lat_length)

def Within (x y t : ℝ) := ∃ n : ℤ, |x-y-n*(2*π)| ≤ t
variable {x y z r s : ℝ}
lemma Within.refl (x : ℝ) : Within x x 0 := ⟨0,by simp⟩
lemma Within.symm (h : Within x y r) : Within y x r := by
  obtain ⟨n,h⟩ := h
  exact ⟨-n,by rw [Int.cast_neg,show y-x- -↑n*(2*π) = -(x-y-↑n*(2*π)) by ring,abs_neg]; exact h⟩
lemma Within.trans (h : Within x y r) (g : Within y z s) : Within x z (r+s) := by
  obtain ⟨n,h⟩ := h
  obtain ⟨m,g⟩ := g
  exact ⟨n+m,by rw [Int.cast_add,show x-z-(↑n+↑m)*(2*π) =
    (x-y-↑n*(2*π))+(y-z-↑m*(2*π)) by ring]; exact Orientation.Joint.bound_add h g⟩
lemma Within.mono (h : Within x y r) (hrs : r ≤ s) : Within x y s :=
  h.imp fun _ h => h.trans hrs

private lemma predecessor {o x : T} (h : x ≠ o) :
    ∃ y, steps o x = steps o y + 1 ∧
      (x = y+a ∨ x = y+b ∨ y = x+a ∨ y = x+b) := by
  by_cases ha : o.1 < x.1
  · exact ⟨x-a,by simp [steps,a]; omega,Or.inl (sub_add_cancel _ _).symm⟩
  by_cases hb : o.2 < x.2
  · exact ⟨x-b,by simp [steps,b]; omega,Or.inr (Or.inl (sub_add_cancel _ _).symm)⟩
  by_cases hc : x.1 < o.1
  · exact ⟨x+a,by simp [steps,a]; omega,Or.inr (Or.inr (Or.inl rfl))⟩
  have hd : x.2 < o.2 := by by_contra hn; exact h (Prod.ext (by omega) (by omega))
  exact ⟨x+b,by simp [steps,b]; omega,Or.inr (Or.inr (Or.inr rfl))⟩

private lemma dual_up (h : Face → ℝ) (o : T) (N : ℕ) (M : ℝ)
    (he : ∀ e : Edge, steps o e.1 ≤ N →
      Within (h (leftFace e)) (h (rightFace e)) M) (x : T) (hx : steps o x ≤ N) :
    Within (h (x,true)) (h (o,true)) (2 * steps o x * M) := by
  have link (u v : T) (hu : steps o u ≤ N) (hv : steps o v ≤ N)
      (h' : u = v+a ∨ u = v+b) : Within (h (u,true)) (h (v,true)) (M+M) := by
    have hi : Within (h (u,true)) (h (v,false)) M := by
      rcases h' with rfl|rfl
      · simpa [leftFace,rightFace] using (he (v+a,1) hu).symm
      · simpa [leftFace,rightFace] using he (v+b,0) hu
    exact hi.trans (show Within (h (v,true)) (h (v,false)) M by
      simpa [leftFace,rightFace] using he (v,2) hv).symm
  by_cases h₀ : x = o
  · subst x; simpa [steps] using Within.refl (h (o,true))
  obtain ⟨y,hy,hxy⟩ := predecessor h₀
  have hy' : steps o y ≤ N := by omega
  have hl : Within (h (x,true)) (h (y,true)) (M+M) := by
    rcases hxy with h'|h'|h'
    · exact link x y hx hy' (Or.inl h')
    · exact link x y hx hy' (Or.inr h')
    · exact (link y x hy' hx h').symm
  apply (hl.trans (dual_up h o N M he y hy')).mono
  rw [hy]
  push_cast
  exact le_of_eq (by ring)
termination_by steps o x
decreasing_by omega


theorem dual_path (h : Face → ℝ) (o f : Face) (D : ℕ) (hd : 1 ≤ D)
    (hf : boxDist o.1 f.1 ≤ D) (M : ℝ) (hm : 0 ≤ M)
    (he : ∀ e : Edge, e.1 ∈ box o.1 D → Within (h (leftFace e)) (h (rightFace e)) M) :
    Within (h f) (h o) (6 * D * M) := by
  have H (e : Edge) (h' : steps o.1 e.1 ≤ 2*D) :
      Within (h (leftFace e)) (h (rightFace e)) M := by
    apply he; simp [box]; unfold steps at h'; omega
  have hf' : steps o.1 f.1 ≤ 2*D := by have := steps_box o.1 f.1; omega
  have first (p : Face) (hp : steps o.1 p.1 ≤ 2*D) :
      Within (h p) (h (p.1,true)) M := by
    obtain ⟨x,b⟩ := p
    cases b
    · simpa [leftFace,rightFace] using (H (x,2) hp).symm
    · exact (Within.refl _).mono hm
  have hu := dual_up h o.1 (2*D) M H f.1 hf'
  apply (((first f hf').trans hu).trans (first o (by simp [steps])).symm).mono
  have h₁ : (steps o.1 f.1:ℝ) ≤ 2*D := by exact_mod_cast hf'
  have h₂ : (1:ℝ) ≤ D := by exact_mod_cast hd
  linarith only [mul_le_mul_of_nonneg_right h₁ hm,
    mul_le_mul_of_nonneg_right h₂ hm]


def field (H : Face → V) (k : Face → ℝ) (f : Face) : Label →+ ℝ where
  toFun a := dot (H f) (lat a.1) + k f * a.2
  map_zero' := by simp [dot]
  map_add' _ _ := by simp [dot]; ring

def edgeCost (U : Edge → V) (v : Edge → ℝ) (e : Edge) := Orientation.sq (U e) + v e ^ 2

lemma edgeCost_nn (U : Edge → V) (v : Edge → ℝ) (e : Edge) : 0 ≤ edgeCost U v e :=
  add_nonneg (sq_nonneg' _) (sq_nonneg _)

variable [d₀ : Regime]
structure Modular (H : Face → V) (k : Face → ℝ) (M : ℝ) where
  U : Edge → V
  v : Edge → ℝ
  first : ∀ e, reciprocal (dual H e - U e)
  second_mod : ∀ e, ∃ n : ℤ, second H k e = v e + n * (2*π)
  scalar : d₀.scalar = true → ∀ e, U e = 0
  cost : ∀ S : Finset Edge, ∑ e ∈ S, edgeCost U v e ≤ M

omit d₀ in
lemma head_length (o f : Face) (e : Edge) {D : ℕ} (hd : 1 ≤ D) (hf : boxDist o.1 f.1 ≤ D)
    (he : e.1 ∈ box o.1 D) :
    √(Orientation.sq (lat (R (head e - base f)))) ≤ 20 * D := by
  let x := head e - base f
  have ht : ‖x‖ ≤ 5 * (D:ℝ) := by
    rw [Prod.norm_def,Int.norm_eq_abs,Int.norm_eq_abs,← Int.cast_abs,← Int.cast_abs,max_le_iff]
    suffices h : |x.1| ≤ 5*(D:ℤ) ∧ |x.2| ≤ 5*(D:ℤ) by exact_mod_cast h
    simp [box] at he
    simp only [boxDist,abs_eq_max_neg] at hf
    unfold x head base
    split_ifs <;> simp only [a,b,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
      abs_eq_max_neg] <;> omega
  have h : Orientation.sq (lat (R x)) = 3 * Orientation.sq (lat x) := by
    simp [lattice_square,R]; ring
  change √(Orientation.sq (lat (R x))) ≤ _
  rw [h,sqrt_mul (by norm_num)]
  have h₃ : √3 ≤ 2 := by rw [sqrt_le_iff]; norm_num
  exact (mul_le_mul h₃ (lat_length x) (sqrt_nonneg _) (by norm_num)).trans (by linarith)

variable {H : Face → V} {k : Face → ℝ} {M : ℝ}

lemma Modular.step (A : Modular H k M) (o f : Face) (e : Edge) {D : ℕ} (hd : 1 ≤ D)
    (hf : boxDist o.1 f.1 ≤ D) (he : e.1 ∈ box o.1 D) (a : Label)
    {L : ℝ} (hl : edgeCost A.U A.v e ≤ L) :
    Within (field H k (leftFace e) a) (field H k (rightFace e) a)
      (22 * D * √L * mass f a) := by
  have hu : √(Orientation.sq (A.U e)) ≤ √L :=
    sqrt_le_sqrt ((le_add_of_nonneg_right (sq_nonneg _)).trans hl)
  have hv : |A.v e| ≤ √L := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt ((le_add_of_nonneg_left (sq_nonneg' _)).trans hl)
  let b := a.1 + a.2 • R (head e)
  obtain ⟨n,hn⟩ := reciprocal_integer (A.first e)
  obtain ⟨m,hm⟩ := A.second_mod e
  refine ⟨n b + m*a.2,?_⟩
  have hid : field H k (leftFace e) a - field H k (rightFace e) a -
      ((n b + m*a.2 : ℤ):ℝ)*(2*π) = dot (A.U e) (lat b) + A.v e * a.2 := by
    rw [Int.cast_add,Int.cast_mul,add_mul,← hn]
    rw [second,dualScalar] at hm
    simp only [field,AddMonoidHom.coe_mk,ZeroHom.coe_mk,dual_eq,b,lat_add,lat_zsmul,dot,
      Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] at hm ⊢
    linear_combination (a.2:ℝ)*hm
  rw [hid]
  have hD : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hq := sq_nonneg' (lat (localVec f a))
  have hc : |(a.2:ℝ)| ≤ (a.2:ℝ)^2 := by
    by_cases hz : a.2 = 0
    · simp [hz]
    have h : (1:ℝ) ≤ |(a.2:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |a.2| by
      simp only [abs_eq_max_neg]; omega)
    nlinarith [sq_abs (a.2:ℝ)]
  have hb : |dot (A.U e) (lat b)| ≤ √L * Orientation.sq (lat (localVec f a)) +
      √L * (20*D) * (a.2:ℝ)^2 := by
    by_cases ht : d₀.scalar = true
    · simp [A.scalar ht,dot]; positivity
    have heq : b = localVec f a + a.2 • R (head e - base f) := by
      simp only [b,localVec,arm,ite_eq_right ht,R_sub,smul_sub]
      abel
    have hu' : |dot (A.U e) (lat (R (head e - base f)))| ≤ √L * (20*D) := by
      apply le_trans _ (mul_le_mul hu (head_length o f e hd hf he) (sqrt_nonneg _) (sqrt_nonneg _))
      rw [← sqrt_mul (sq_nonneg' _),← sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (sq_dot_le _ _)
    rw [heq,lat_add,lat_zsmul,show ∀ x y : V, dot (A.U e) (x + (a.2:ℝ) • y) =
        dot (A.U e) x + dot (A.U e) y * a.2 by intros; simp [dot]; ring]
    exact Orientation.Joint.bound_add ((dot_length _ _).trans
      (mul_le_mul_of_nonneg_right hu hq)) (Orientation.Joint.bound_mul hu' hc)
  apply (Orientation.Joint.bound_add hb (Orientation.Joint.bound_mul hv hc)).trans
  unfold mass
  linarith only [mul_le_mul_of_nonneg_right hD (mul_nonneg (sqrt_nonneg L) hq),
    mul_le_mul_of_nonneg_right hD (mul_nonneg (sqrt_nonneg L) (sq_nonneg (a.2:ℝ))),
    mul_nonneg (sqrt_nonneg L) hq,mul_nonneg (sqrt_nonneg L) (sq_nonneg (a.2:ℝ))]
end Melting.Lower

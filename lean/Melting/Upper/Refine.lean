import Melting.Upper.DoubleCost

/-! Iterated subdivision. The elastic constant may grow with depth.
The quadratic cost of the prescribed fine curls is never increased. -/
noncomputable section
open Orientation Finset
namespace Melting.Upper.Block

abbrev Leaves (d : ℕ) := Fin d → Fin 4
abbrev Charges (d : ℕ) := Face → Leaves d → V
def mass {d : ℕ} (Q : Charges d) (f : Face) := ∑ i, Orientation.sq (Q f i)
def realizes {d : ℕ} (X : Edge → V) (Q : Charges d) :=
  ∀ f, ∑ i, Q f i = curl X f

def refined {d : ℕ} (Q : Charges (d+1)) : Charges d :=
  fun f j => Q (parent f).1 (Fin.cons (parent f).2 j)
def branch {d : ℕ} (Q : Charges (d+1)) (f : Face) (i : Fin 4) := ∑ j : Leaves d, Q f (Fin.cons i j)

def subdivide : (d : ℕ) → (Edge → V) → Charges d → (Edge → V)
  | 0,X,_ => X
  | d+1,X,Q => subdivide d (double X (branch Q)) (refined Q)

variable {d : ℕ} {X : Edge → V} {Q : Charges (d+1)}

lemma leaves_sum {M : Type} [AddCommMonoid M] (f : Leaves (d+1) → M) :
    ∑ i, ∑ j : Leaves d, f (Fin.cons i j) = ∑ k, f k := by
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => Fin 4)).sum_comp f,Fintype.sum_prod_type]
  rfl

lemma branch_sum (h : realizes X Q) (f) : ∑ i, branch Q f i = curl X f :=
  (leaves_sum (Q f)).trans (h f)

lemma next_realizes (h : realizes X Q) : realizes (double X (branch Q)) (refined Q) := by
  intro f
  have he := double_curl (branch_sum h) (parent f).1 (parent f).2
  rw [child_parent] at he
  exact he.symm

lemma next_mass {C : ℝ} (h : Limited (mass Q) C) : Limited (mass (refined Q)) C := by
  intro S
  let g := fun p : Face × Fin 4 => ∑ j : Leaves d, Orientation.sq (Q p.1 (Fin.cons p.2 j))
  have hp : Function.Injective parent := fun x y he => by
    simpa using congrArg (fun p => child p.1 p.2) he
  apply le_trans (b := ∑ p ∈ S.image (fun f => (parent f).1) ×ˢ (univ : Finset (Fin 4)), g p)
  · apply sum_le_sum_of_injOn parent hp.injOn
    · intro z hz
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_image_of_mem _ hf,mem_univ _⟩
    · exact fun _ _ => le_rfl
    · exact fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg' _
  rw [sum_product]
  apply le_trans _ (h (S.image (fun f => (parent f).1)))
  apply sum_le_sum
  intro f _
  exact (leaves_sum (fun i => Orientation.sq (Q f i))).le

lemma branch_mass {C : ℝ} (h : Limited (mass Q) C) :
    Limited (total4 (branch Q)) ((4:ℝ)^d*C) := by
  intro S
  apply le_trans _ (mul_le_mul_of_nonneg_left (h S) (by positivity : 0 ≤ (4:ℝ)^d))
  rw [mul_sum]
  apply sum_le_sum
  intro f _
  rw [mass,← leaves_sum,mul_sum]
  apply sum_le_sum
  intro i _
  simpa only [branch,Leaves,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using
    sq_sum (fun j : Leaves d => Q f (Fin.cons i j))

def price : ℕ → ℝ
  | 0 => 1
  | n+1 => price n * (36 + 180*(4:ℝ)^n + 1)

lemma price_pos (d : ℕ) : 0 < price d := by
  induction d <;> rw [price] <;> positivity

theorem subdivision_cost {d : ℕ} {Q : Charges d} (h : realizes X Q)
    {B C : ℝ} (hb : Limited (fun e => P X e ^ 2) B) (hc : Limited (mass Q) C) :
    Limited (fun e => P (subdivide d X Q) e ^ 2) (price d * (B+C)) ∧
    Limited (fun f => Orientation.sq (curl (subdivide d X Q) f)) C := by
  have hb' : 0 ≤ B := by simpa using hb ∅
  have hc' : 0 ≤ C := by simpa using hc ∅
  induction d generalizing X B with
  | zero =>
    rw [subdivide,price,one_mul]
    refine ⟨fun S => (hb S).trans (by linarith),fun D => ?_⟩
    apply le_trans _ (hc D)
    apply sum_le_sum
    intro f _
    rw [← h f,mass]
    simp [Leaves]
  | succ d ih =>
    obtain ⟨he,hr⟩ := ih (next_realizes h)
      (double_cost (branch_sum h) hb (branch_mass hc)) (next_mass hc) (by positivity)
    rw [subdivide,price]
    refine ⟨fun S => (he S).trans ?_,hr⟩
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (price_pos _).le
    linarith only [hb',hc',show 0 ≤ (4:ℝ)^d*B by positivity]

lemma subdivision_add (d : ℕ) (X Y : Edge → V) (Q R : Charges d) :
    subdivide d (X+Y) (Q+R) = subdivide d X Q + subdivide d Y R := by
  induction d generalizing X Y with
  | zero => rfl
  | succ d ih =>
    have h : branch (Q+R) = branch Q + branch R := by
      funext f i; simp [branch,sum_add_distrib]
    rw [subdivide,subdivide,subdivide,h,double_add]
    exact ih _ _ (refined Q) (refined R)

lemma subdivision_smul (d : ℕ) (a : ℝ) (X : Edge → V) (Q : Charges d) :
    subdivide d (a • X) (a • Q) = a • subdivide d X Q := by
  induction d generalizing X with
  | zero => rfl
  | succ d ih =>
    have h : branch (a • Q) = a • branch Q := by
      funext f i; simp [branch,smul_sum]
    rw [subdivide,subdivide,h,double_smul]
    exact ih _ (refined Q)

lemma subdivision_star (d : ℕ) (X : Edge → V) (Q : Charges d) (e : Edge) (he : e ∈ starEdges 0) :
    subdivide d X Q e = ((2:ℝ)^d)⁻¹ • X e := by
  induction d generalizing X with
  | zero => simp [subdivide]
  | succ d ih =>
    rw [subdivide,ih,star_double _ _ e he,half,smul_smul,pow_succ,mul_inv,one_div]

def IntegralCurls (X : Edge → V) := ∀ f, ∃ z, curl X f = lat z

lemma subdivision_integral {d : ℕ} {Q : Charges d} (h : realizes X Q)
    (hq : ∀ f i, ∃ z, Q f i = lat z) : IntegralCurls (subdivide d X Q) := by
  induction d generalizing X with
  | zero =>
    intro f
    rw [subdivide,← h f,Fintype.sum_unique]
    exact hq _ _
  | succ d ih =>
    rw [subdivide]
    exact ih (next_realizes h) (fun f i => hq _ _)

end Melting.Upper.Block

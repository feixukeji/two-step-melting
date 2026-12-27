import Melting.Lower.Blocks

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

open Orientation.Joint (Compare triad)

/-- The minimum radius is 2^shift. -/
class Regime where
  scalar : Bool
  shift : ℕ

variable [d₀ : Regime]

def Allowed (a : Label) : Prop := d₀.scalar = true → a.1 = 0
def arm (f : Face) := if d₀.scalar then (0:T) else R (base f)
def localVec (f : Face) (a : Label) := a.1 + a.2 • arm f
def mass (f : Face) (a : Label) := Orientation.sq (lat (localVec f a)) + (a.2:ℝ)^2
def weightSq (F : Finset Face) (q : Charges) := ∑ f ∈ F, mass f (q f)
def inside (F : Finset Face) (q : Charges) (o : Face) (D : ℕ) :=
  ∀ f ∈ F, q f ≠ 0 → boxDist o.1 f.1 ≤ D

@[simp] lemma localVec_zero (f : Face) : localVec f 0 = 0 := by simp [localVec]
@[simp] lemma localVec_neg (f : Face) (a : Label) : localVec f (-a) = -localVec f a := by
  simp [localVec,add_comm]
@[simp] lemma mass_zero (f : Face) : mass f 0 = 0 := by simp [mass]
@[simp] lemma mass_neg (f : Face) (a : Label) : mass f (-a) = mass f a := by
  simp [mass,lattice_square]
lemma mass_nonneg (f : Face) (a : Label) : 0 ≤ mass f a :=
  add_nonneg (sq_nonneg' _) (sq_nonneg _)
lemma mass_gap (f : Face) {a : Label} (ha : a ≠ 0) : 1 ≤ mass f a := by
  by_cases h : a.2 = 0
  · have h₁ : a.1 ≠ 0 := fun he => ha (Prod.ext he h)
    simpa [mass,localVec,h] using lattice_gap h₁
  have hh : (1:ℤ) ≤ a.2^2 := by have := sq_pos_of_ne_zero h; omega
  exact le_add_of_nonneg_of_le (sq_nonneg' _) (by exact_mod_cast hh)

def levy (f : Face) (m : Label) := ticket (localVec f m) * ticket (m.2,0)
lemma levy_pos (f : Face) (a : Label) : 0 < levy f a := mul_pos (ticket_pos _) (ticket_pos _)

lemma levy_sum (f : Face) (D : Finset Label) : ∑ a ∈ D, levy f a ≤ 1 := by
  let g : Label → T × T := fun a => (localVec f a, (a.2,0))
  have hi : Function.Injective g := by
    intro a b he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have h : a.2 = b.2 := congrArg Prod.fst h₂
    unfold localVec at h₁
    rw [h] at h₁
    exact Prod.ext (add_right_cancel h₁) h
  let A := D.image (fun a => (g a).1)
  let B := D.image (fun a => (g a).2)
  have hs : D.image g ⊆ A ×ˢ B := image_subset_iff.mpr fun a ha =>
    mem_product.mpr ⟨mem_image_of_mem _ ha,mem_image_of_mem _ ha⟩
  let h := fun x : T × T => ticket x.1 * ticket x.2
  change ∑ a ∈ D, h (g a) ≤ 1
  rw [← sum_image hi.injOn]
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => (mul_pos (ticket_pos _) (ticket_pos _)).le)).trans
  rw [sum_product]
  simp only [← mul_sum,← sum_mul]
  exact (mul_le_of_le_one_right (sum_nonneg fun _ _ => (ticket_pos _).le) (ticket_sum _)).trans (ticket_sum _)

def loss := 2 + 2 * lotteryMass
omit d₀ in
lemma loss_pos : 0 < loss := by unfold loss; linarith [lotteryMass_pos]

def penalty (K D : ℝ) (f : Face) (a : Label) :=
  K * Orientation.sq (lat (localVec f a)) + D * (a.2:ℝ)^2
def coeff (K D : ℝ) (f : Face) (a : Label) := exp (-penalty K D f a) / levy f a

lemma coeff_bound {K D u : ℝ} (hu : u ≤ K) (hd : u ≤ D) (f : Face) {a : Label} (ha : a ≠ 0) :
    |coeff K D f a| ≤ exp (-(u-loss) * mass f a) := by
  have ht : taxicab (a.2,0) ≤ 2 * (a.2:ℝ)^2 := by
    simpa [lattice_square] using taxicab_le_sq (a.2,0)
  have hp : u * mass f a ≤ penalty K D f a := by
    rw [mass,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hu (sq_nonneg' _))
      (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
  have hw := mul_le_mul_of_nonneg_left (mass_gap f ha) lotteryMass_pos.le
  have hm := lotteryMass_pos
  rw [coeff,abs_of_pos (div_pos (exp_pos _) (levy_pos _ _)),div_le_iff₀ (levy_pos _ _),
    levy,ticket,ticket,div_mul_div_comm,← mul_div_assoc,le_div_iff₀ (by positivity),
    ← exp_add,← exp_add]
  have hv := show lotteryMass ≤ exp lotteryMass by linarith [add_one_le_exp lotteryMass]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_self_le_mul_self hm.le hv) (exp_nonneg _))
  rw [← exp_add,← exp_add,exp_le_exp,loss]
  unfold mass at hw hp ⊢
  linarith only [hw,hp,ht,taxicab_le_sq (localVec f a)]

/-- A finite comparison only needs the finitely many labels of its differences. -/
structure Frame (F : Finset Face) (N : ℕ) where
  q : Fin N → Charges
  kernel : Fin N → Fin N → ℝ
  phase : Fin N → ℝ
  outside : ∀ i f, f ∉ F → q i f = 0
  total : ∀ i, ∑ f ∈ F, q i f = 0
  allow : ∀ i f, Allowed (q i f)

variable {F : Finset Face} {N : ℕ} {p : Frame F N} {r : ℝ} {w v : Charges → ℝ}

def accepts (p : Frame F N) (r : ℝ) (w : Charges → ℝ) : Prop :=
  Compare (fun i j => p.kernel i j * w (p.q i - p.q j)) p.phase r

lemma accepts.add (hw : accepts p r w) (hv : accepts p r v) :
    accepts p r (w+v) := by
  unfold accepts at *
  simp only [Pi.add_apply,mul_add]
  exact hw.add hv

lemma accepts.scale (hw : accepts p r w) {a : ℝ} (ha : 0 ≤ a) :
    accepts p r (a • w) := by
  unfold accepts at *
  convert hw.scale ha using 1
  funext i j
  simp [mul_left_comm]

lemma accepts.congr (hw : accepts p r w)
    (he : ∀ i j, w (p.q i - p.q j) = v (p.q i - p.q j)) :
    accepts p r v := by
  unfold accepts at *
  simp_rw [he] at hw
  exact hw

lemma accepts.sum {ι : Type} (D : Finset ι) (g : ι → Charges → ℝ)
    (hg : ∀ i ∈ D, accepts p r (g i)) : accepts p r (∑ i ∈ D, g i) := by
  unfold accepts at *
  simp only [Finset.sum_apply,mul_sum]
  exact Compare.sum D _ hg
end Melting.Lower

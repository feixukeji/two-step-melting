import Melting.Fine.Scalar.Rows
import Mathlib.Order.Filter.Curry

/-! A normalized mean square for fields in a box. The order of
limits is time refinement, then box size, then wave number. -/
noncomputable section
open Orientation Finset Real Filter
open scoped Topology RealInnerProductSpace Classical
namespace Melting.Fine.Scalar

abbrev Point := V × ℕ × ℕ
def bulk : Filter Point := (𝓝[≠] (0 : V)).curry (atTop.curry atTop)
lemma often {P : Point → Prop} :
    (∀ᶠ s in bulk, P s) ↔ ∀ᶠ k in 𝓝[≠] (0:V), ∀ᶠ n in atTop, ∀ᶠ m in atTop, P (k,n,m) := by
  simp only [bulk,eventually_curry_iff]
lemma eventually_n {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) : ∀ᶠ s in bulk, P s.2.1 :=
  often.mpr (.of_forall fun _ => h.mono fun _ hn => .of_forall fun _ => hn)
lemma eventually_k {P : V → Prop} (h : ∀ᶠ k in 𝓝[≠] 0, P k) : ∀ᶠ s in bulk, P s.1 :=
  often.mpr (h.mono fun _ hk => .of_forall fun _ => .of_forall fun _ => hk)

abbrev Path (n m : ℕ) := History (m+1) (Signs (Index n))
abbrev Field (n m : ℕ) := Path n m → Output n
abbrev Family := ∀ s : Point, Field s.2.1 s.2.2

variable {n m : ℕ} {a b : ℝ} {X Y : Field n m}

def width (n : ℕ) : ℝ := n+1
lemma width_pos (n : ℕ) : 0 < width n := by unfold width; positivity
lemma index_card (n : ℕ) : (Fintype.card (Index n) : ℝ) = (n+2:ℝ)^2*7 := by
  simp [Index,pad,Fintype.card_prod,Fintype.card_sum,Channel,Axis,box_size]; ring
lemma index_le (n : ℕ) : (Fintype.card (Index n) : ℝ) ≤ 36 * width n ^ 2 := by
  rw [index_card,width]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]
lemma Uniform.norm {x : Output n} (hx : Uniform a x) (ha : 0 ≤ a) :
    ‖x‖ ≤ 6*a * width n := by
  have hw := width_pos n
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  have hh := sum_le_sum (s := univ) fun i _ => sq_le_sq.mpr ((hx i).trans (le_abs_self _))
  rw [sum_const,nsmul_eq_mul,card_univ] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right (index_le n) (sq_nonneg a)).trans_eq (by ring))

def rms (X : Field n m) : ℝ := √(avg fun ω => ‖X ω‖^2) / width n
lemma rms_nn (X : Field n m) : 0 ≤ rms X := div_nonneg (sqrt_nonneg _) (width_pos _).le
lemma avg_nn {I : Type} [Fintype I] [Nonempty I] {f : I → ℝ} (h : ∀ i, 0 ≤ f i) :
    0 ≤ avg f := (avg_const (I := I) (0:ℝ)).symm.trans_le (avg_mono h)
lemma rms_sq (X : Field n m) : (rms X * width n)^2 = avg fun ω => ‖X ω‖^2 := by
  rw [rms,div_mul_cancel₀ _ (width_pos _).ne',sq_sqrt (avg_nn fun _ => sq_nonneg _)]
lemma rms_le (ha : 0 ≤ a) :
    rms X ≤ a ↔ (avg fun ω => ‖X ω‖^2) ≤ (a*width n)^2 := by
  rw [← rms_sq,sq_le_sq₀ (mul_nonneg (rms_nn X) (width_pos _).le)
    (mul_nonneg ha (width_pos _).le),mul_le_mul_iff_left₀ (width_pos _)]

lemma rms_mono (ha : 0 ≤ a) (h : ∀ ω, ‖X ω‖ ≤ a * ‖Y ω‖) : rms X ≤ a*rms Y := by
  rw [rms_le (mul_nonneg ha (rms_nn _)),mul_assoc,mul_pow,rms_sq,← avg_mul]
  exact avg_mono fun ω => (pow_le_pow_left₀ (norm_nonneg _) (h ω) 2).trans_eq (mul_pow _ _ _)

lemma rms_bound (ha : 0 ≤ a) (h : ∀ ω, ‖X ω‖ ≤ a*width n) : rms X ≤ a :=
  (rms_le ha).mpr (avg_le fun ω => pow_le_pow_left₀ (norm_nonneg _) (h ω) _)
lemma rms_uniform (ha : 0 ≤ a) (h : ∀ ω, Uniform a (X ω)) : rms X ≤ 6*a :=
  rms_bound (by positivity) fun ω => (h ω).norm ha
lemma rms_const (x : Output n) : rms (m := m) (fun _ => x) = ‖x‖/width n := by
  rw [rms,avg_const,sqrt_sq (norm_nonneg _)]
lemma rms_zero (n m : ℕ) : rms (0 : Field n m) = 0 := by simp [rms]
lemma rms_neg (X : Field n m) : rms (-X) = rms X := by simp [rms]
lemma rms_symm (X Y : Field n m) : rms (X-Y) = rms (Y-X) := by rw [← rms_neg,neg_sub]

lemma avg_cauchy {I : Type} [Fintype I] (f g : I → ℝ) :
    (avg fun i => f i*g i)^2 ≤ avg (fun i => f i^2)*avg (fun i => g i^2) := by
  simp only [avg,smul_eq_mul,mul_pow]
  rw [mul_mul_mul_comm (Fintype.card I:ℝ)⁻¹ _ (Fintype.card I:ℝ)⁻¹,← pow_two]
  exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

lemma rms_add (X Y : Field n m) : rms (X+Y) ≤ rms X+rms Y := by
  have hf := rms_nn X
  have hg := rms_nn Y
  have hw := width_pos n
  rw [rms_le (add_nonneg hf hg),add_mul,add_sq,rms_sq,rms_sq]
  have h (ω) : ‖(X+Y) ω‖^2 ≤ ‖X ω‖^2 + 2*(‖X ω‖*‖Y ω‖) + ‖Y ω‖^2 := by
    simpa [add_sq,mul_assoc] using pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (X ω) (Y ω)) 2
  apply (avg_mono h).trans
  rw [avg_add,avg_add,avg_mul,mul_assoc]
  apply add_le_add_left
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (sq_le_sq₀ (avg_nn fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (mul_nonneg hf hw.le) (mul_nonneg hg hw.le))).mp
  rw [mul_pow,rms_sq,rms_sq]
  exact avg_cauchy _ _

lemma rms_triangle (X Y Z : Field n m) : rms (X-Z) ≤ rms (X-Y)+rms (Y-Z) :=
  (congrArg rms (sub_add_sub_cancel X Y Z)).symm.trans_le (rms_add _ _)
lemma rms_sub (X Y : Field n m) : rms (X-Y) ≤ rms X + rms Y := by
  rw [sub_eq_add_neg]; exact (rms_add _ _).trans_eq (by rw [rms_neg])
lemma rms_pred (X : Field n m) : rms (predict X) ≤ rms X := by
  rw [rms_le (rms_nn _),rms_sq]
  exact predict_l2 _
lemma rms_mean (X : Field n m) : ‖avg X‖ ≤ rms X*width n := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (rms_nn _) (width_pos _).le)).mp
  rw [rms_sq]; exact avg_sq_le _
lemma rms_smul (a : ℝ) (X : Field n m) : rms (a • X) = |a| * rms X := by
  simp only [rms,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,avg_mul,
    sqrt_mul (sq_nonneg _),sqrt_sq (abs_nonneg _),mul_div_assoc]

def Near (X Y : Family) := ∀ ε : ℝ, 0 < ε → ∀ᶠ s in bulk, rms (X s-Y s) ≤ ε
def Bounded (X : Family) := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in bulk, rms (X s) ≤ C

namespace Near
variable {F G H J : Family}
@[refl] lemma refl (F : Family) : Near F F := fun _ he => .of_forall fun _ => by
  rw [sub_self,rms_zero]; exact he.le
@[symm] lemma symm (h : Near F G) : Near G F := by
  intro ε he; filter_upwards [h ε he] with s hs
  rwa [rms_symm]
@[trans] lemma trans (h : Near F G) (g : Near G H) : Near F H := by
  intro ε he
  filter_upwards [h _ (half_pos he),g _ (half_pos he)] with s hs ht
  exact (rms_triangle _ (G s) _).trans (by linarith)
lemma add (h : Near F G) (g : Near H J) : Near (F+H) (G+J) := by
  intro ε he
  filter_upwards [h _ (half_pos he),g _ (half_pos he)] with s hs ht
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm]
  exact (rms_add _ _).trans (by linarith)
lemma sub (h : Near F G) (g : Near H J) : Near (F-H) (G-J) := by
  intro ε he
  filter_upwards [h _ (half_pos he),g _ (half_pos he)] with s hs ht
  rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm]
  exact (rms_sub _ _).trans (by linarith)

lemma scale (h : Near F G) {a : Point → ℝ} {C : ℝ} (hc : 0 < C)
    (ha : ∀ᶠ s in bulk, |a s| ≤ C) :
    Near (fun s => a s • F s) (fun s => a s • G s) := by
  intro ε he
  filter_upwards [h _ (div_pos he hc),ha] with s hs ht
  rw [← smul_sub,rms_smul]
  exact (mul_le_mul ht hs (rms_nn _) hc.le).trans_eq (mul_div_cancel₀ _ hc.ne')

lemma bounded (h : Near F G) (hg : Bounded G) : Bounded F := by
  obtain ⟨C,hc,hC⟩ := hg
  refine ⟨1+C,by positivity,?_⟩
  filter_upwards [h _ one_pos,hC] with s hs ht
  have hi := rms_add (F s-G s) (G s)
  rw [sub_add_cancel] at hi
  linarith
end Near

end Melting.Fine.Scalar

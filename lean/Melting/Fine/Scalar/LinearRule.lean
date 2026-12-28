import Melting.Fine.Scalar.RootLimit

/-! A bounded perturbation has a uniformly local linear response
after truncating the cluster size. -/
noncomputable section
open Orientation Real Finset Filter
open Melting.Fine.Upper (SetE Connected part_mem)
open Melting.Upper (grid_triangle grid_symm)
open scoped Classical RealInnerProductSpace Topology
namespace Melting.Fine.Scalar
local notation "ρ" => Melting.Upper.grid

variable {n m d : ℕ} {B : ℝ} {X Y : Output n} {A : SetE}

lemma loc_uniform {S : Finset (Index n)} {x : T} (hs : S ⊆ neighbors n d x)
    (hb : 0 ≤ B) (hu : ∀ j ∈ S, |X j| ≤ B) :
    loc S X ≤ √(volumeBound d)*B := by
  apply (sq_le_sq₀ (loc_nn _ _) (by positivity)).mp
  rw [loc_sq,mul_pow,sq_sqrt (volume_pos _).le]
  apply (sum_le_sum fun i hi => sq_le_sq.mpr ((hu i hi).trans (le_abs_self _))).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hs)).trans
    (volume_le _ _ _)) (sq_nonneg _)

lemma choose_tail (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, 1/4*(1/2:ℝ)^d * B ≤ ε := by
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (1/4)).mul_const B
  rw [mul_zero,zero_mul] at ht
  exact (ht.eventually_le_const he).exists

namespace Gas
lemma scope (ha : A ∈ short n d) {i : Index n} (hi : i ∈ neighborhood n A) :
    neighborhood n A ⊆ neighbors n (reach d) i.1 := by
  have hc : close i.1 d A := ⟨(part_mem.mp (mem_filter.mp ha).1).2,
    (mem_filter.mp ha).2,(mem_filter.mp hi).2⟩
  intro j hj
  obtain ⟨e,he,hg⟩ := (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_univ _,(grid_triangle _ e.1 _).trans
    ((Nat.add_le_add_left hg _).trans (hc.near (x := i.1) he))⟩

lemma uniform_short (ha : A ∈ short n d) (hb : 0 ≤ B) (hu : Uniform B X) :
    loc (neighborhood n A) X ≤ √(volumeBound (reach d))*B := by
  rcases (neighborhood n A).eq_empty_or_nonempty with hh|⟨i,hi⟩
  · rw [hh,loc,sum_empty,sqrt_zero]; positivity
  exact loc_uniform (scope ha hi) hb fun j _ => hu j

variable {w β r L : ℝ} (h : Warm w β r L)

lemma jac_bound (d : ℕ) (X : Output n) (i : Index n) (hb : 0 ≤ B)
    (hu : ∀ j ∈ neighbors n (reach d) i.1, |Y j| ≤ B) :
    |jac h d X Y i| ≤ √(volumeBound (reach d))*B := by
  rw [← unit_inner,jac,LocalRule.matrix_test]
  have hv := sqrt_nonneg (volumeBound (reach d))
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ ((mul_le_mul_of_nonneg_right (short_budget h n d i)
    (mul_nonneg hv hb)).trans (mul_le_of_le_one_left (mul_nonneg hv hb) (by norm_num)))
  rw [sum_mul]
  apply sum_le_sum
  intro A ha
  apply ((rules h n A).second _ _ _).trans
  rw [loc_unit]
  by_cases hi : i ∈ (rules h n A).support
  · rw [ite_eq_left hi,ite_eq_left hi,mul_one]
    have hs := scope ha hi
    exact mul_le_mul_of_nonneg_left (loc_uniform hs hb fun _ hj => hu _ (hs hj)) (rules h n A).nn
  rw [ite_eq_right hi,ite_eq_right hi,mul_zero,zero_mul,zero_mul]

lemma jac_lip (d : ℕ) (X Y u : Output n) (hb : 0 ≤ B) (hu : Uniform B u) :
    ‖jac h d X u-jac h d Y u‖ ≤ (√(volumeBound (reach d))*B)*‖X-Y‖ := by
  let M := √(volumeBound (reach d))*B
  have hm : 0 ≤ M := by unfold M; positivity
  apply norm_bound (by positivity)
  intro v
  rw [jac,jac,inner_sub_left,LocalRule.matrix_test,LocalRule.matrix_test,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have ht := (short_budget h n d).bilinear (by norm_num) v (X-Y)
  apply le_trans _ ((mul_le_mul_of_nonneg_right ht hm).trans (by
    change _ ≤ M*‖X-Y‖*‖v‖
    linarith only [mul_nonneg (mul_nonneg hm (norm_nonneg (X-Y))) (norm_nonneg v)]))
  rw [sum_mul]
  apply sum_le_sum
  intro A ha
  apply ((rules h n A).hLip X Y v u).trans
  rw [mul_right_comm _ (loc _ u)]
  exact mul_le_mul_of_nonneg_left (uniform_short ha hb hu)
    (mul_nonneg (mul_nonneg (rules h n A).nn (loc_nn _ _)) (loc_nn _ _))

namespace Warm
def grad (F : Family) : Family := fun s => (model h s.2.1).F.grad ∘ F s
def Hess (F : Family) (s : Point) : Field s.2.1 s.2.2 →ₗ[ℝ] Field s.2.1 s.2.2 where
  toFun G ω := (model h s.2.1).U (F s ω) (G ω)
  map_add' _ _ := by funext; simp
  map_smul' _ _ := by funext; simp
def linear (F G : Family) : Family := fun s => h.Hess F s (G s)
def partialH (d : ℕ) (F G : Family) : Family := fun s ω => jac h d (F s ω) (G s ω)

lemma grad_lip (F G : Family) (s : Point) :
    rms (h.grad F s - h.grad G s) ≤ 1/4*rms (F s-G s) :=
  rms_mono (by norm_num) fun ω => (all_budget h s.2.1).lip (by norm_num) (F s ω) (G s ω)

lemma linear_le (F G : Family) (s : Point) : rms (h.linear F G s) ≤ 1/4*rms (G s) :=
  rms_mono (by norm_num) fun ω => (all_budget h s.2.1).op (by norm_num) (F s ω) (G s ω)

lemma linear_dist (F G H : Family) (s : Point) :
    rms (h.linear F G s-h.linear F H s) ≤ 1/4*rms (G s-H s) := by
  unfold linear; rw [← map_sub]; exact h.linear_le F (G-H) s

lemma linear_near (F : Family) {G H : Family} (he : Near G H) :
    Near (h.linear F G) (h.linear F H) := by
  intro ε hp
  filter_upwards [he _ hp] with s hs
  exact (h.linear_dist F G H s).trans (by linarith)

lemma grad_regular {F : Family} (hf : RegularField F) : RegularField (h.grad F) := by
  intro ε he
  obtain ⟨G,⟨l,B,_,hG⟩,hg⟩ := hf ε he
  obtain ⟨d,hd⟩ := choose_tail 6 (half_pos he)
  let W : Family := fun s => drift h d ∘ G s
  refine ⟨W,⟨reach d+l,1/4,by norm_num,?_⟩,?_⟩
  · filter_upwards [hG] with s hs
    exact hs.transform (F := drift h d) (fun _ _ hx hy _ _ hh => drift_local h hx hy hh)
      (by norm_num) (fun _ => score_uniform h (short_budget h _ _) _)
  filter_upwards [hg] with s hs
  have ht : rms (h.grad G s-W s) ≤ 6*(1/4*(1/2)^d) :=
    rms_uniform (by positivity) fun ω => drift_tail h d (G s ω)
  apply (rms_triangle _ (h.grad G s) _).trans
  linarith only [ht,hs,h.grad_lip F G s,hd,he]

lemma truncation (d : ℕ) (F G : Family) (s : Point) :
    rms (h.linear F G s-h.partialH d F G s) ≤ 1/4*(1/2)^d*rms (G s) :=
  rms_mono (by positivity) fun ω => jac_tail h d (F s ω) (G s ω)

lemma partial_regular (d : ℕ) {F G : Family} (hf : RegularField F) (hg : Simple G) :
    RegularField (h.partialH d F G) := by
  obtain ⟨l,B,hb,hG⟩ := hg
  intro ε he
  obtain ⟨δ,hδ,_,hh⟩ := choose_small (√(volumeBound (reach d))*B) he
  obtain ⟨H,⟨j,C,_,hH⟩,ht⟩ := hf δ hδ
  refine ⟨h.partialH d H G,⟨reach d+(j+l),√(volumeBound (reach d))*B,by positivity,?_⟩,?_⟩
  · filter_upwards [hH,hG] with s hs hu
    refine ⟨by positivity,fun ω i => jac_bound h d _ _ hb (fun _ _ => hu.bound ω _),?_⟩
    intro x y hx hy ω η hev i
    exact jac_local h (d := d) (hx.mono (Nat.le_add_right _ _)) (hy.mono (Nat.le_add_right _ _))
      ((hs.mono (Nat.le_add_right j l) le_rfl).agree hx hy hev)
      ((hu.mono (Nat.le_add_left l j) le_rfl).agree hx hy hev) i
  filter_upwards [ht,hG] with s hs hu
  exact (rms_mono (Y := F s-H s) (by positivity : 0 ≤ √(volumeBound (reach d))*B)
    (fun ω => jac_lip h d (F s ω) (H s ω) (G s ω) hb (hu.bound ω))).trans
    ((mul_le_mul_of_nonneg_left hs (by positivity)).trans hh)

lemma linear_regular {F G : Family} (hf : RegularField F) (hg : RegularField G) :
    RegularField (h.linear F G) := by
  apply RegularField.closure
  intro ε he
  obtain ⟨H,hH,ht⟩ := hg ε he
  obtain ⟨B,_,hb⟩ := hH.bounded
  obtain ⟨d,hd⟩ := choose_tail B (half_pos he)
  refine ⟨_,h.partial_regular d hf hH,?_⟩
  filter_upwards [ht,hb] with s hs hu
  have hh := (h.truncation d F H s).trans ((mul_le_mul_of_nonneg_left hu
    (by positivity)).trans hd)
  apply (rms_triangle _ (h.linear F H s) _).trans
  linarith only [h.linear_dist F G H s,hh,hs,he]

lemma partial_comm (d : ℕ) (F : Family) {G : Family} (hg : Simple G)
    {a} (ha : Slow a) :
    Near (h.partialH d F (act (wave a) G)) (act (wave a) (h.partialH d F G)) := by
  obtain ⟨_,B,hb,hG⟩ := hg
  intro ε he
  obtain ⟨δ,hδ,_,hh⟩ := choose_small (6*√(volumeBound (reach d))*B) he
  filter_upwards [hG,ha.small (reach d) δ hδ] with s hs ht
  apply le_trans _ hh
  rw [show 6*√(volumeBound (reach d))*B*δ = 6*(√(volumeBound (reach d))*(δ*B)) by ring]
  apply rms_uniform (by positivity)
  intro ω i
  change |(jac h d (F s ω) (mult (a s) _ (G s ω)) -
    mult (a s) _ (jac h d (F s ω) (G s ω))) i| ≤ _
  rw [PiLp.sub_apply,mult_apply,← smul_eq_mul,← PiLp.smul_apply,← map_smul,
    ← PiLp.sub_apply,← map_sub]
  apply jac_bound h _ _ _ (by positivity)
  intro j hj
  rw [PiLp.sub_apply,mult_apply,PiLp.smul_apply,smul_eq_mul,← sub_mul,abs_mul,abs_sub_comm]
  exact mul_le_mul (ht _ _ (mem_filter.mp hj).2) (hs.bound _ _) (abs_nonneg _) hδ.le

lemma linear_comm (F : Family) {G : Family} (hg : RegularField G)
    {a} (ha : Slow a) :
    Near (h.linear F (act (wave a) G)) (act (wave a) (h.linear F G)) := by
  apply near_closure
  intro ε he
  obtain ⟨H,hH,ht⟩ := hg ε he
  obtain ⟨B,_,hb⟩ := hH.bounded
  obtain ⟨d,hd⟩ := choose_tail B (show 0 < ε/4 by positivity)
  refine ⟨_,_,h.partial_comm d F hH ha,?_⟩
  filter_upwards [ht,hb] with s hs hu
  have hh (V : Family) (hv : rms (V s) ≤ B) := (h.truncation d F V s).trans
    ((mul_le_mul_of_nonneg_left hv (by positivity)).trans hd)
  apply (add_le_add (rms_triangle _ (h.linear F (act (wave a) H) s) _)
    ((ha.contract.dist _ _ s).trans (rms_triangle _ (h.linear F H s) _))).trans
  linarith only [h.linear_dist F G H s,h.linear_dist F (act (wave a) G) (act (wave a) H) s,
    ha.contract.dist G H s,hs,hh H hu,hh _ ((ha.contract.rms H s).trans hu)]

end Warm
end Gas
end Melting.Fine.Scalar

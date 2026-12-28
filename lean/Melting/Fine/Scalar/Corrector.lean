import Melting.Fine.Scalar.LinearRule

/-! The terminal history is independent of the chosen source. At this
history we solve the linearized equation for arbitrary energy inputs,
including constant inputs outside the range of the projection. -/
noncomputable section
open Orientation Real Filter
open scoped Classical RealInnerProductSpace Topology
namespace Melting.Fine.Scalar
variable {F G : Family} {n m : ℕ}

lemma fixed_regular (f : Family → Family) (h : ∀ X Y s,
    rms (f X s-f Y s) ≤ 1/4*rms (X s-Y s))
    (hr : ∀ X, RegularField X → RegularField (f X)) (he : f F = F) :
    RegularField F := by
  obtain ⟨B,hb,hB⟩ := (hr _ simple_zero.regular).bounded
  have ht (j : ℕ) : RegularField (f^[j] 0) ∧
      ∀ᶠ s in bulk, rms (F s-f^[j] 0 s) ≤ (1/4:ℝ)^j*(2*B) := by
    induction j with
    | zero =>
      refine ⟨simple_zero.regular,?_⟩
      filter_upwards [hB] with s hs
      have hi := h F 0 s
      rw [he,Pi.zero_apply,sub_zero] at hi
      have hh := rms_add (F s-f 0 s) (f 0 s)
      rw [sub_add_cancel] at hh
      simp only [Function.iterate_zero_apply,Pi.zero_apply,sub_zero,pow_zero,one_mul]
      linarith only [hh,hi,hs,hb]
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hr _ ih.1,?_⟩
      filter_upwards [ih.2] with s hs
      have hi := h F (f^[j] 0) s
      rw [he] at hi
      rw [pow_succ',mul_assoc]
      exact hi.trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  apply RegularField.closure
  intro ε hε
  have hi := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).mul_const (2*B)
  rw [zero_mul] at hi
  obtain ⟨j,hj⟩ := (hi.eventually_le_const hε).exists
  exact ⟨_,(ht j).1,(ht j).2.mono fun _ hs => hs.trans hj⟩

def forecast (F : Family) : Family := fun s => predict (F s)

lemma forecast_dist (F G : Family) (s : Point) :
    rms (forecast F s - forecast G s) ≤ rms (F s-G s) := by
  exact (congrArg rms (predict_sub (F s) (G s))).symm.trans_le (rms_pred _)
lemma forecast_act (D : Ops) (F : Family) : forecast (act D F) = act D (forecast F) := by
  funext s ω; exact (predict_map (D s) (F s) ω).symm
lemma forecast_times (a : Point → ℝ) (F : Family) :
    forecast (times a F) = times a (forecast F) := by
  funext s ω; exact predict_smul (F s) ω (a s)
lemma forecast_rank (F : Family) : rank (forecast F) = rank F := by
  funext s; unfold rank uptake forecast
  rw [avg_predict]

namespace Gas.Warm
variable {w β r L : ℝ} (h : Warm w β r L)

lemma unique_linear {I E : Type} [Fintype I] [Nonempty I] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ} [NeZero m] {C : ℝ}
    (N : Noise I E) {U : E → E →ₗ[ℝ] E} {J : Jet E} (hh : Hessian J U C)
    (Y : History m I → E) (v : E) : ∃! Z, N.act U Y v Z = Z := by
  have hc := N.act_contract hh Y v
  exact ⟨_,hc.fixedPoint_isFixedPt,fun _ hz => hc.fixedPoint_unique hz⟩

def flow (F : Family) := act h.p.feedback (forecast F)
lemma flow_dist (F G : Family) (s : Point) : rms (h.flow F s-h.flow G s) ≤ rms (F s-G s) :=
  (h.p.approximable.contract.dist _ _ _).trans (forecast_dist F G s)
lemma flow_regular (hf : RegularField F) : RegularField (h.flow F) :=
  (h.propagate hf.prediction).reg
lemma flow_comm (hf : RegularField F) {p q} (ht : Tone p q) :
    Near (h.flow (act (wave (pulse q)) F))
      (act (wave (pulse q)) (h.flow F + rank F)) := by
  have hi := (h.propagate (show RegularField (forecast F) from hf.prediction)).low ht
  unfold comm at hi
  rw [forecast_rank] at hi
  unfold flow; rw [forecast_act,act_add,add_comm]
  simpa only [sub_add_cancel] using hi.add
    (Near.refl (act (wave (pulse q)) (act h.p.feedback (forecast F))))

def base (n m : ℕ) : Field n m :=
  ((model h n).response 0).choose (m+1)
lemma base_solves (n m : ℕ) :
    (h.p.N n).Solves (mesh (m+1)) (model h n).F 0 (h.base n m) :=
  (((model h n).response 0).choose_spec.choose_spec.1 _ (Nat.succ_pos m)).1
def state : Family := fun s => h.base s.2.1 s.2.2

lemma state_regular : RegularField h.state := by
  apply fixed_regular (fun F => h.raw + h.flow (h.grad F))
  · intro X Y s
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_left_eq_sub]
    exact (h.flow_dist _ _ _).trans (h.grad_lip _ _ _)
  · exact fun _ hr => h.raw_reg.add (h.flow_regular (h.grad_regular hr))
  funext s ω
  have he := h.base_solves s.2.1 s.2.2 ω
  rw [zero_add] at he
  exact he.symm

def fixedZ (n m : ℕ) (v : Output n) : Field n m :=
  (unique_linear (h.p.N n) (model h n).hess (h.base n m) v).choose
lemma fixedZ_eq (n m : ℕ) (v : Output n) :
    (h.p.N n).act (model h n).U (h.base n m) v (h.fixedZ n m v) = h.fixedZ n m v :=
  (unique_linear (h.p.N n) (model h n).hess (h.base n m) v).choose_spec.1
lemma fixedZ_unique {v : Output n} (Z : Field n m)
    (hz : (h.p.N n).act (model h n).U (h.base n m) v Z = Z) :
    Z = h.fixedZ n m v :=
  (unique_linear (h.p.N n) (model h n).hess (h.base n m) v).choose_spec.2 _ hz

def tangent (n m : ℕ) : Output n →ₗ[ℝ] Field n m where
  toFun := h.fixedZ n m
  map_add' v u := by
    symm
    apply h.fixedZ_unique
    funext ω
    have he (X Y : Field n m) : predict (X+Y) ω = predict X ω + predict Y ω := by
      simp only [predict,past,Pi.add_apply,avg_add]
    rw [Noise.act,he,map_add (h.p.N n).T,add_add_add_comm,map_add,Pi.add_apply]
    exact congrArg₂ (·+·) (congrFun (h.fixedZ_eq n m v) ω) (congrFun (h.fixedZ_eq n m u) ω)
  map_smul' c v := by
    symm
    apply h.fixedZ_unique
    funext ω
    rw [RingHom.id_apply,Noise.act,predict_smul,map_smul,← smul_add,map_smul,Pi.smul_apply]
    exact congrArg (c • ·) (congrFun (h.fixedZ_eq n m v) ω)

section Uniqueness
variable {I E : Type} [Fintype I] [Nonempty I] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} [NeZero m] {C B r : ℝ}
    (N : Noise I E) {U : E → E →ₗ[ℝ] E} {J : Jet E}
lemma act_point (hh : Hessian J U C) (Y : History m I → E) (v : E)
    (Z : History m I → E) (hz : N.act U Y v Z = Z) (ω) : 3*‖Z ω‖ ≤ ‖v‖ :=
  (mul_le_mul_of_nonneg_left (norm_le_pi_norm Z ω) (by norm_num : (0:ℝ) ≤ 3)).trans
    (N.act_third hh Y v Z hz)
lemma unique_base (hJ : Regular B 0 J) {Y Z : History m I → E}
    (hY : N.Solves r J 0 Y) (hZ : N.Solves r J 0 Z) : Y = Z := by
  have ht := N.fields_lip hJ hY hZ
  rw [sub_self,norm_zero,mul_zero] at ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ht (norm_nonneg _)))
end Uniqueness

lemma tangent_bound (n m : ℕ) (v : Output n) (ω) : 3*‖h.tangent n m v ω‖ ≤ ‖v‖ :=
  act_point (h.p.N n) (model h n).hess _ _ _ (h.fixedZ_eq n m v) ω

lemma actual_limit (n : ℕ) (g : Face → V) :
    let v := h.p.V₀ n g
    Tendsto (fun m => ‖v‖^2 + ⟪avg (h.tangent n m v),v⟫) atTop
      (𝓝 ((2*β*w)^2*moment (domain n) w β g)) := by
  intro v
  obtain ⟨Y,Z,hy,hz⟩ := (model h n).response g
  have he (m : ℕ) : h.tangent n m v = Z (m+1) := by
    obtain ⟨hs,ht⟩ := hy (m+1) (Nat.succ_pos _)
    rw [unique_base _ (model h n).regular hs (h.base_solves n m)] at ht
    exact (h.fixedZ_unique _ ht).symm
  simp_rw [he]
  exact hz.comp (tendsto_add_atTop_nat 1)

def response (F : Family) : Family := fun s => h.tangent _ _ (avg (F s))
def update (F Z : Family) := h.linear h.state (F+h.flow Z)
def Steady (F Z : Family) := h.update F Z = Z
def Static (F : Family) := ∀ s ω, F s ω = avg (F s)

lemma response_eq (hf : Static F) : h.Steady F (h.response F) := by
  funext s ω
  have ht := congrFun (h.fixedZ_eq s.2.1 s.2.2 (avg (F s))) ω
  change (model h s.2.1).U _ (F s ω + h.flow (h.response F) s ω) = _
  rw [hf s ω]
  exact ht

lemma update_lip (F X Y : Family) (s : Point) :
    rms (h.update F X s-h.update F Y s) ≤ 1/4*rms (X s-Y s) := by
  apply (h.linear_dist _ _ _ _).trans
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_left_eq_sub]
  exact mul_le_mul_of_nonneg_left (h.flow_dist _ _ _) (by norm_num)

lemma response_regular (hf : Static F) (hr : RegularField F) :
    RegularField (h.response F) :=
  fixed_regular _ (h.update_lip F) (fun _ hh => h.linear_regular h.state_regular
    (hr.add (h.flow_regular hh))) (h.response_eq hf)

lemma steady_near (F : Family) {Z W : Family} (hz : h.Steady F Z)
    (hw : Near (h.update F W) W) : Near Z W := by
  intro ε he
  filter_upwards [hw _ (half_pos he)] with s hs
  have ht := h.update_lip F Z W s
  rw [show h.update F Z = Z from hz] at ht
  linarith only [ht,hs,he,rms_triangle (Z s) (h.update F W s) (W s)]

end Gas.Warm
end Melting.Fine.Scalar

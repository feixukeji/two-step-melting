import Melting.Upper.Discrete
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Every real center is attained. Minimize the shifted log partition function.
Four lattice atoms suffice for coercivity, and the first moment identifies
the directional derivatives. -/
noncomputable section
open Orientation Real Filter
namespace Melting.Upper

variable {κ R : ℝ}

private lemma untilted_bound (hk : 1 ≤ κ) (i : T) :
    taxicab i ^ 2 / 4 ≤ κ * Orientation.sq (lat i) := by
  have h := mul_le_mul_of_nonneg_right hk (sq_nonneg' (lat i))
  rw [one_mul] at h
  apply le_trans _ h
  simp only [taxicab,Int.norm_eq_abs,lat_sq]
  linarith only [sq_nonneg (|(i.1:ℝ)| - |(i.2:ℝ)|),sq_abs (i.1:ℝ),sq_abs (i.2:ℝ),
    sq_nonneg ((i.1:ℝ)+(i.2:ℝ))]

lemma compact_bound (hk : 1 ≤ κ) {h : V} (hR : ‖h‖ ≤ R) (i : T) :
    weight κ h i ≤ exp ((2*R+2)^2 - 2*taxicab i) := by
  rw [weight,logWeight,exp_le_exp]
  have hd := (le_abs_self _).trans (dot_abs h (vec i))
  have hp := (norm_nonneg _).trans hR
  linarith only [hd,untilted_bound hk i,sq_nonneg (2*R+2-taxicab i/2),
    mul_le_mul (mul_le_mul_of_nonneg_left hR (by norm_num : (0:ℝ) ≤ 2))
      (vec_le i) (norm_nonneg _) (by positivity)]

lemma normalizer_continuous (hk : 1 ≤ κ) : Continuous (normalizer κ) := by
  apply continuous_iff_continuousAt.mpr
  intro h
  let R := ‖h‖+1
  have hcont : ContinuousOn (normalizer κ) (Metric.ball (0:V) R) := by
    apply continuousOn_tsum (f := fun i x => weight κ x i)
      (fun i => by unfold weight logWeight dot; fun_prop)
      (massBound_sum ((2*R+2)^2)).summable
    intro i x hx
    rw [Metric.mem_ball,dist_zero_right] at hx
    rw [Real.norm_eq_abs,abs_of_pos (show 0 < weight κ x i from exp_pos _)]
    exact (compact_bound hk hx.le i).trans (exp_le_exp.mpr (by linarith [taxi_pos i]))
  exact hcont.continuousAt (Metric.isOpen_ball.mem_nhds (by simp [R]))

def objective (κ : ℝ) (v h : V) := log (normalizer κ h) - dot h v

private lemma large_atom (N : ℕ) (h : V) : ∃ i : T,
    (N:ℝ)*‖h‖ ≤ dot h (vec i) ∧ Orientation.sq (lat i) = (N:ℝ)^2 := by
  have aux (x : ℝ) : ∃ m : ℤ, x*m = (N:ℝ)*|x| ∧ (m:ℝ)^2 = (N:ℝ)^2 := by
    rcases le_total 0 x with hx|hx
    · exact ⟨N,by simp [abs_of_nonneg hx,mul_comm]⟩
    · exact ⟨-(N:ℤ),by simp [abs_of_nonpos hx,mul_comm]⟩
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  rcases le_total |h.1| |h.2| with he|he
  · obtain ⟨m,ha,hb⟩ := aux h.2
    refine ⟨(0,m),?_⟩
    simp [max_eq_right he,dot,vec,lat_sq,ha,hb]
  · obtain ⟨m,ha,hb⟩ := aux h.1
    refine ⟨(m,0),?_⟩
    simp [max_eq_left he,dot,vec,lat_sq,ha,hb]

lemma objective_min (hk : 1 ≤ κ) (v : V) :
    ∃ h, ∀ x, objective κ v h ≤ objective κ v x := by
  have hc : Continuous (objective κ v) := ((normalizer_continuous hk).log
    (fun h => (normalizer_pos hk h).ne')).sub (by unfold dot; fun_prop)
  obtain ⟨N,hN⟩ := exists_nat_gt (2*‖v‖+1)
  apply hc.exists_forall_le' 0
  refine mem_cocompact.mpr ⟨_,isCompact_closedBall (0:V)
    (objective κ v 0 + κ*N^2),?_⟩
  intro h hh
  change objective κ v 0 ≤ objective κ v h
  rw [Set.mem_compl_iff,Metric.mem_closedBall,dist_zero_right,not_le] at hh
  obtain ⟨i,hi,he⟩ := large_atom N h
  have hm : weight κ h i ≤ normalizer κ h :=
    (normalizer_bounds hk le_rfl h).1.summable.le_tsum i (fun _ _ => exp_nonneg _)
  have hl := log_le_log (exp_pos _) hm
  rw [log_exp,logWeight,he] at hl
  change objective κ v 0 ≤ log (normalizer κ h) - dot h v
  linarith only [hh,hi,hl,(le_abs_self _).trans (dot_abs h v),
    mul_le_mul_of_nonneg_right hN.le (norm_nonneg h)]

lemma log_deriv (hk : 1 ≤ κ) (h d : V) :
    HasDerivAt (fun t : ℝ => log (normalizer κ (h+t • d))) (dot d (mean κ h)) 0 := by
  let R := ‖h‖ + ‖d‖
  let g := fun (i : T) (t : ℝ) => weight κ (h+t • d) i
  let dg := fun (i : T) (t : ℝ) => g i t * dot d (vec i)
  have hd (i : T) (t : ℝ) : HasDerivAt (g i) (dg i t) t := by
    have he : g i = fun s : ℝ => exp (logWeight κ h i + s * dot d (vec i)) := by
      funext s
      simp [g,weight,logWeight,dot]
      ring_nf
    unfold dg
    rw [he]
    simpa using (((hasDerivAt_id' t).mul_const (dot d (vec i))).const_add
      (logWeight κ h i)).exp
  have hb (i : T) (t : ℝ) (ht : t ∈ Set.Ioo (-1:ℝ) 1) :
      ‖dg i t‖ ≤ 2*‖d‖ * exp ((2*R+2)^2-taxicab i) := by
    have hR : ‖h + t • d‖ ≤ R := by
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_eq_abs]
      exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) (abs_lt.mpr ht).le) _
    have hv : ‖vec i‖ ≤ exp (taxicab i) := by
      linarith only [vec_le i,add_one_le_exp (taxicab i)]
    unfold dg g
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (show 0 < weight κ (h+t • d) i from exp_pos _),Real.norm_eq_abs]
    apply (mul_le_mul (compact_bound hk hR i) ((dot_abs _ _).trans
      (mul_le_mul_of_nonneg_left hv (by positivity))) (abs_nonneg _) (exp_nonneg _)).trans
    rw [mul_left_comm,← exp_add,show (2*R+2)^2-2*taxicab i+taxicab i =
      (2*R+2)^2-taxicab i by ring]
  have hz : (0:ℝ) ∈ Set.Ioo (-1:ℝ) 1 := by constructor <;> norm_num
  have hs := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := dg)
    ((massBound_sum ((2*R+2)^2)).mul_left (2*‖d‖)).summable isOpen_Ioo
    (convex_Ioo _ _).isPreconnected (fun i t _ => hd i t) hb hz
    (by simpa [g] using (normalizer_bounds hk le_rfl h).1.summable) hz
  have ht : HasDerivAt (fun t : ℝ => normalizer κ (h+t • d)) (∑' i, dg i 0) 0 := hs
  have hl := ht.log (by simpa using (normalizer_pos hk h).ne')
  have hm := ((law_envelope hk le_rfl h).bary_sum).1
  have hm' := ((hm.mapL (ContinuousLinearMap.fst ℝ ℝ ℝ)).mul_left d.1).add
    ((hm.mapL (ContinuousLinearMap.snd ℝ ℝ ℝ)).mul_left d.2)
  convert hl using 1
  simp only [zero_smul,add_zero,← tsum_div_const]
  symm
  apply HasSum.tsum_eq
  refine hm'.congr_fun fun i => ?_
  simp [dg,g,dot,law]
  ring

theorem mean_onto (hk : 1 ≤ κ) (v : V) : ∃ h, mean κ h = v := by
  obtain ⟨h,hh⟩ := objective_min hk v
  refine ⟨h,?_⟩
  have he (d : V) : dot d (mean κ h) - dot d v = 0 := by
    have hm : IsLocalMin (fun t : ℝ => objective κ v (h+t • d)) 0 := by
      apply Eventually.of_forall
      intro t
      simpa using hh (h+t • d)
    apply hm.hasDerivAt_eq_zero
    refine (log_deriv hk h d).sub ?_
    have hlin : (fun t : ℝ => dot (h+t • d) v) = fun t : ℝ => dot h v + t * dot d v := by
      funext t; simp [dot]; ring
    rw [hlin]
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (dot d v)).const_add (dot h v))
  ext
  · simpa [dot,sub_eq_zero] using he (1,0)
  · simpa [dot,sub_eq_zero] using he (0,1)

end Melting.Upper

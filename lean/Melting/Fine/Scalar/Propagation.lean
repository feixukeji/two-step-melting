import Melting.Fine.Scalar.Reference

/-! The covariance preserves approximation by stationary local rules.
The commutator with a plane wave only sees the mean longitudinal mode. -/
noncomputable section
open Orientation Real Finset Filter
open scoped Classical RealInnerProductSpace
namespace Melting.Fine.Scalar
variable {w β r L : ℝ} {F G : Family} {C B : ℝ} {d n m : ℕ}

def times (a : Point → ℝ) (F : Family) : Family := fun s => a s • F s

lemma RegularField.times (h : RegularField F) {a : Point → ℝ}
    (hc : 0 ≤ C) (ha : ∀ᶠ s in bulk, |a s| ≤ C) : RegularField (Scalar.times a F) := by
  intro ε he
  obtain ⟨δ,hδ,_,hh⟩ := choose_small C he
  obtain ⟨G,⟨d,B,hb,hG⟩,h₁⟩ := h _ hδ
  refine ⟨Scalar.times a G,⟨d,C*B,by positivity,?_⟩,?_⟩
  · filter_upwards [hG,ha] with s hs ht
    exact (hs.scale _).mono le_rfl (mul_le_mul_of_nonneg_right ht hb)
  filter_upwards [ha,h₁] with s hs ht
  rw [Scalar.times,Scalar.times,← smul_sub,rms_smul]
  exact (mul_le_mul hs ht (rms_nn _) hc).trans hh

lemma rank_times (a : Point → ℝ) (F : Family) :
    rank (times a F) = times a (rank F) := by
  funext s
  rw [rank,times,uptake_smul,mul_smul]; rfl

lemma comm_times (D : Ops) (a : Point → T → ℝ) (b : Point → ℝ) (F : Family) :
    comm D a (times b F) = times b (comm D a F) := by
  unfold comm times
  rw [act_smul,act_smul,act_smul,act_smul]
  funext s; exact (smul_sub _ _ _).symm

structure Propagates (P : Parameters w β r) (F : Family) : Prop where
  reg : RegularField (act P.feedback F)
  low : ∀ {p q}, Tone p q →
    Near (comm P.feedback (pulse q) F) (act (wave (pulse q)) (rank F))

namespace Propagates
variable {P : Parameters w β r}

lemma zero (P : Parameters w β r) : Propagates P 0 := by
  have he (D : Ops) : act D 0 = 0 := by funext s ω; exact map_zero _
  have hr : rank 0 = 0 := by funext s; simp [rank,uptake,avg]
  refine ⟨by rw [he]; exact simple_zero.regular,fun _ => ?_⟩
  simp only [comm,he,hr,sub_zero]; exact Near.refl _

lemma add (h : Propagates P F) (g : Propagates P G) : Propagates P (F+G) := by
  refine ⟨by rw [act_add]; exact h.reg.add g.reg,fun ht => ?_⟩
  rw [comm_add,rank_add,act_add]; exact (h.low ht).add (g.low ht)

lemma scale (h : Propagates P F) {a : Point → ℝ} (hc : 0 < C)
    (ha : ∀ᶠ s in bulk, |a s| ≤ C) : Propagates P (times a F) := by
  refine ⟨?_,fun ht => ?_⟩
  · unfold times; rw [act_smul]; exact h.reg.times hc.le ha
  rw [comm_times,rank_times]
  unfold times
  rw [act_smul]
  exact (h.low ht).scale hc ha

lemma sum {ι : Type} (s : Finset ι) (f : ι → Family)
    (h : ∀ i, Propagates P (f i)) : Propagates P (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero _
  | @insert i s hi ih => rw [sum_insert hi]; exact (h i).add ih

lemma closure (h : ∀ ε : ℝ, 0 < ε → ∃ G : Family, Propagates P G ∧
    ∀ᶠ s in bulk, rms (F s-G s) ≤ ε) : Propagates P F := by
  have hd := P.approximable.contract
  constructor
  · apply RegularField.closure
    intro ε he
    obtain ⟨G,hG,h₁⟩ := h _ he
    exact ⟨_,hG.reg,h₁.mono fun s hs => (hd.dist F G s).trans hs⟩
  intro p q ht
  apply near_closure
  intro ε he
  obtain ⟨G,hG,h₁⟩ := h (ε/3) (by positivity)
  refine ⟨_,_,hG.low ht,?_⟩
  filter_upwards [h₁,ray_unit] with s hs hr
  apply (add_le_add (comm_dist hd ht.slow F G s)
    ((ht.slow.contract.dist _ _ s).trans (rank_dist F G s hr))).trans
  linarith

lemma congr (h : Propagates P G) (he : Near F G) : Propagates P F :=
  closure fun ε hp => ⟨G,h,he ε hp⟩

lemma centered (hc : 0 ≤ B) (h : ∀ᶠ s in bulk, Cylinder d B (F s) ∧ Centered d B (F s)) :
    Propagates P F := by
  refine ⟨P.approximable.regular hc h,?_⟩
  intro p q ht
  have hr : Near (rank F) 0 := by
    intro ε he
    filter_upwards [h] with s hs
    have hz : avg (F s) = 0 := by
      ext i; rw [avg_coord,hs.2.zero,PiLp.zero_apply]
    simp only [rank,uptake,hz,inner_zero_left,zero_div,zero_smul,Pi.zero_apply,sub_zero,rms_zero]
    exact he.le
  have hz : act (wave (pulse q)) 0 = 0 := by funext s ω; exact map_zero _
  have he := hr.symm.act ht.slow.contract
  rw [hz] at he
  exact (P.approximable.centered_comm hc (h.mono fun _ g => g.2) ht.slow).trans he
end Propagates

lemma fixed_simple (c : Cell) : Simple (repeatCell fun _ => c) :=
  repeat_simple (norm_nonneg c) (.of_forall fun _ i => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ _)

namespace Gas.Warm
variable (h : Warm w β r L)
include h

lemma constant (c : Cell) : Propagates h.p (repeatCell fun _ => c) := by
  let F := repeatCell fun _ => c
  let W := repeatFace fun _ => middle c
  have he : F = flatField c + W := by
    funext s ω
    change column _ c = column _ (flat c)+column _ (facesVec (middle c))
    rw [flat,map_sub,sub_add_cancel]
  have hp : act h.p.projection W = 0 := by
    funext s ω; exact h.p.constant_face _ _
  have hh : Near (act h.p.projection F) (flatField c) := by
    rw [he,act_add,hp,add_zero]; exact h.p.flat_fixed _
  refine ⟨?_,?_⟩
  · rw [h.p.feedback_eq]
    exact (((fixed_simple _).regular).congr hh).sub (h.p.ref_regular (fixed_simple c))
  intro p q ht
  let A := wave (pulse q)
  have h₁ : Near (act h.p.projection (act A F))
      (act A (flatField c)+act A (rank F)) := by
    have hr : act A (rank F) = fun s => dot (middle c) (ray s) • plane q ray s := by
      unfold F; rw [rank_column,act_smul]; rfl
    rw [hr,he,act_add,act_add]
    exact (h.p.flat_wave c ht.slow).add (h.face_projection ht (middle c))
  have h₂ : Near (comm h.p.projection (pulse q) F) (act A (rank F)) := by
    have hm : Near (act A (act h.p.projection F)) (act A (flatField c)) :=
      hh.act ht.slow.contract
    have hh' := h₁.sub hm
    rw [add_sub_cancel_left] at hh'
    exact hh'
  have h₃ : comm h.p.feedback (pulse q) F =
      comm h.p.projection (pulse q) F - comm h.p.referenceOp (pulse q) F := by
    unfold comm
    rw [h.p.feedback_eq,h.p.feedback_eq,act_sub,sub_sub_sub_comm]
  change Near (comm _ _ F) _
  rw [h₃]
  simpa only [sub_zero] using h₂.sub (h.p.ref_comm (fixed_simple c) ht.slow)

lemma column (c : Point → Cell) (hc : 0 ≤ B) (hb : ∀ᶠ s in bulk, ∀ i, |c s i| ≤ B) :
    Propagates h.p (repeatCell c) := by
  let f := fun i : Channel => times (fun s => c s i) (repeatCell fun _ => Pi.single i 1)
  have he : repeatCell c = ∑ i, f i := by
    funext s ω
    rw [Finset.sum_apply,Finset.sum_apply]
    ext j
    simp [f,times,repeatCell,column_apply,Pi.single_apply,-Fintype.sum_sum_type]
  rw [he]
  exact Propagates.sum _ _ fun i => (h.constant _).scale (a := fun s => c s i)
    (show 0 < B+1 by positivity) (hb.mono fun _ hs => by linarith [hs i])

end Gas.Warm

def typical (d : ℕ) (X : Field n m) : Cell :=
  if h : ∃ x : ↥(pad n), Deep d x then fun i => avg X (h.choose,i) else 0
lemma typical_bound {X : Field n m} (h : Cylinder d B X) (i : Channel) :
    |typical d X i| ≤ B := by
  unfold typical; split
  · dsimp only; rw [avg_coord]; exact abs_avg_le fun _ => h.bound _ _
  · simpa using h.nn
lemma typical_eq {X : Field n m} (h : Cylinder d B X) {x} (hx : Deep d x) (i : Channel) :
    typical d X i = avg X (x,i) := by
  have hh : ∃ x : ↥(pad n), Deep d x := ⟨x,hx⟩
  rw [typical,dite_eq_left hh]
  exact h.mean hh.choose_spec hx i

lemma typical_error {X : Field n m} (hs : Cylinder d B X) (hn : 2*d ≤ n) :
    rms (X - (centered d X + fun _ => column n (typical d X))) ≤ border n d * (2*B) := by
  have hb := hs.nn
  rw [← zero_add (border _ _ * _),← mul_zero (6:ℝ)]
  apply rms_strip le_rfl (by positivity) hn
  · rintro ω ⟨x,i⟩ hx
    simp only [Pi.sub_apply,Pi.add_apply,PiLp.sub_apply,PiLp.add_apply,centered,
      column_apply,restrict_in (i := (x,i)) hx,typical_eq hs hx,sub_add_cancel,sub_self,abs_zero,le_refl]
  intro ω i hh
  simp only [Pi.sub_apply,Pi.add_apply,PiLp.sub_apply,PiLp.add_apply,centered,
    column_apply,restrict_out hh,zero_add,two_mul]
  exact (abs_sub _ _).trans (add_le_add (hs.bound _ _) (typical_bound hs _))

lemma Gas.Warm.propagate (h : Gas.Warm w β r L) (hf : RegularField F) : Propagates h.p F := by
  apply Propagates.closure
  intro ε he
  obtain ⟨G,⟨d,B,hb,hG⟩,h₁⟩ := hf _ (half_pos he)
  let W := repeatCell fun s => typical d (G s)
  let Z : Family := fun s => centered d (G s)
  have hw : Propagates h.p W := h.column _ hb (hG.mono fun _ hs => typical_bound hs)
  have hz : Propagates h.p Z := Propagates.centered (by positivity : 0 ≤ 2*B)
    (d := d) (hG.mono fun _ hs => hs.center)
  refine ⟨_,hz.add hw,?_⟩
  filter_upwards [hG,h₁,eventually_border d (2*B) (half_pos he)] with s hs ht hi
  apply (rms_triangle _ (G s) _).trans
  apply (add_le_add ht _).trans_eq (add_halves _)
  exact (typical_error hs hi.1).trans hi.2

end Melting.Fine.Scalar

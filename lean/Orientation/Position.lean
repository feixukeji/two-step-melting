import Orientation.Green
import Orientation.Airy

/-! Apply the row-average estimate directly to the path functional in the
stress extension argument. This avoids projection of an integer path in ℓ². -/
noncomputable section
open Real
namespace Orientation

def pathVec (p : Edge →₀ ℤ) (v : V) (e : Edge) := (p e:ℝ) • v
def pathLoss (x y : T) (v : V) := 512 * sq v * log (2 + radius x y)

lemma pathLoss_nonneg (x y : T) (v : V) : 0 ≤ pathLoss x y v := by
  have hr : 0 ≤ radius x y := sqrt_nonneg _
  exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg' _)) (log_nonneg (by linarith))

lemma path_integral {x y : T} {p : Edge →₀ ℤ} (hp : Routes x y p) (v : V) (u : T → V) :
    ∑ e ∈ p.support, dot (pathVec p v e) (d u e) = dot v (u x) - dot v (u y) := by
  rw [← hp (fun z => dot v (u z))]
  apply Finset.sum_congr rfl
  intro e _
  simp [pathVec,dot,d]
  ring

lemma path_estimate {x y : T} {p : Edge →₀ ℤ} (hp : Routes x y p) (v : V)
    (z : projected) :
    ‖work p.support (pathVec p v) z‖ ≤ √(pathLoss x y v) * ‖z‖ := by
  let X := recover z
  have hl : Lift z.val X := recovered z
  obtain ⟨u,_,hu⟩ := closed_potential X hl.closed
  have he : X = d u := funext hu
  let S := hl.finite.toFinset
  have ho (e : Edge) (h : e ∉ S) : X e = 0 :=
    by_contra fun hn => h (hl.finite.mem_toFinset.mpr hn)
  have hn : ‖z‖^2 = ∑ e ∈ S, P X e ^ 2 := by
    have hh := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) z.val
    have ht : ‖z‖ ^ 2 = ∑' e, z.val e ^ 2 := by
      simpa [Real.norm_eq_abs] using hh
    rw [ht,tsum_eq_sum (s := S)]
    · simp_rw [hl.proj]
    · intro e h
      rw [← hl.proj]
      simp [P,dot,ho e h]
  let w := fun i => dot v (u i)
  have hw (e : Edge) : bondCost w e = dot v (X e) ^ 2 := by
    rw [he]
    simp [w,bondCost,d,dot]
    ring
  have hzero (e : Edge) (h : e ∉ S) : bondCost w e = 0 := by simp [hw,ho e h,dot]
  have hC : totalCost w S ≤ sq v * (4 * ‖z‖^2) := by
    rw [hn]
    apply le_trans _ (mul_le_mul_of_nonneg_left (korn_finset S X ho hl.closed) (sq_nonneg' v))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    rw [hw]
    unfold sq dot
    linarith only [sq_nonneg (v.1*(X e).2-v.2*(X e).1)]
  have hr : 0 ≤ radius x y := sqrt_nonneg _
  have ht := (green w S hzero x y).trans (mul_le_mul_of_nonneg_left hC
    (mul_nonneg (by norm_num) (log_nonneg (by linarith))))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Real.norm_eq_abs,sq_abs,mul_pow,sq_sqrt (pathLoss_nonneg _ _ _)]
  change (∑ e ∈ p.support, dot (pathVec p v e) (X e))^2 ≤ _
  rw [he,path_integral hp]
  apply ht.trans_eq
  unfold pathLoss
  ring

theorem path_split {x y : T} {p : Edge →₀ ℤ} (hp : Routes x y p) (v : V) :
    ∃ (s : Edge → ℝ) (h : Face → V),
      (∀ e, cut p.support (pathVec p v) e = s e • dir e + dual h e) ∧
      ∀ S : Finset Edge, ∑ e ∈ S, s e ^ 2 ≤ pathLoss x y v := by
  let G := pathVec p v
  let L := work p.support G
  obtain ⟨φ,hφ,hN⟩ := exists_extension_norm_eq projected
    (L.mkContinuous _ (path_estimate hp v))
  have hb : ‖φ‖ ≤ √(pathLoss x y v) :=
    hN.le.trans (L.mkContinuous_norm_le (sqrt_nonneg _) (path_estimate hp v))
  have hh (y : StressSpace) (X : Edge → V) (h : Lift y X) :
      φ y = ∑ e ∈ p.support, dot (G e) (X e) := by
    let z : projected := ⟨y,X,h⟩
    change φ z.val = _
    rw [hφ z]
    change ∑ e ∈ p.support, dot (G e) (recover z e) = _
    rw [(recovered z).unique h]
  obtain ⟨h,he⟩ := dual_potential _ (dual_balance p.support G φ hh)
  refine ⟨asStress φ,h,fun e => ?_,fun S => ?_⟩
  · rw [he]
    dsimp [G]
    abel
  · exact (stress_partial φ S).trans ((pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq
      (sq_sqrt (pathLoss_nonneg _ _ _)))

lemma reciprocal_path {v : V} (hv : reciprocal v) (p : Edge →₀ ℤ) (e : Edge) :
    reciprocal (cut p.support (pathVec p v) e) := by
  have he : cut p.support (pathVec p v) e = (p e:ℝ) • v := by
    by_cases h : e ∈ p.support
    · simp [cut,h,pathVec]
    · simp [cut,h,Finsupp.notMem_support_iff.mp h]
  rw [he]
  obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := hv
  have hd (u : V) : dot ((p e:ℝ) • v) u = p e * dot v u := by simp [dot]; ring
  refine ⟨⟨p e * m,?_⟩,⟨p e * n,?_⟩⟩
  · rw [hd,hm,Int.cast_mul]; ring
  · rw [hd,hn,Int.cast_mul]; ring

/-- It is enough here to allow arbitrary reciprocal shifts in the joint
bound, with the common coefficient K/β on both squared norms. -/
def WrappedJoint (Λ : Region) (E : Expectation) (K β : ℝ) : Prop :=
  ∀ (s : Edge → ℝ) (h : Face → V) (R : Edge → V), (∀ e, reciprocal (R e)) →
    ∀ M : ℝ, (∀ S : Finset Edge,
      (∑ e ∈ S, s e ^ 2) + (∑ e ∈ S, sq (dual h e - R e)) ≤ M) →
    exp (-(K / β) * M) ≤ E (fun z => cos (jointObs Λ s h z))

theorem position_lower {Λ : Region} {w : Core} {β K : ℝ}
    (hj : WrappedJoint Λ (gibbs Λ w β) K β)
    (x y : T) {v : V} (hv : reciprocal v) :
    (2 + radius x y) ^ (-(1024*K)*sq v / β) ≤ gibbs Λ w β (position v x y) := by
  obtain ⟨p,hp⟩ := routes_exist x y
  obtain ⟨s,h,he,hb⟩ := path_split hp v
  have hu := hj s h _ (reciprocal_path hv p) (2 * pathLoss x y v) (by
    intro S
    have hd (e : Edge) : sq (dual h e - cut p.support (pathVec p v) e) = s e ^ 2 := by
      rw [he]
      have h₁ := dir_sq e
      simp [sq,dot] at h₁ ⊢
      linarith only [congrArg (fun t => s e ^ 2 * t) h₁]
    simp_rw [hd]
    linarith [hb S])
  have hr : 0 ≤ radius x y := sqrt_nonneg _
  rw [rpow_def_of_pos (by positivity : 0 < 2 + radius x y)]
  refine le_trans ?_ (hu.trans_eq ?_)
  · unfold pathLoss
    exact le_of_eq (congrArg exp (by ring))
  · apply gibbs_congr
    intro z
    rw [position_path hp hv]
    exact congrArg cos (split_observable Λ p.support (pathVec p v) s h he z).symm

end Orientation

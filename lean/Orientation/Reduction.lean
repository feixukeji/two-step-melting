import Orientation.Variance
import Orientation.Split

/-! Reduction of the finite-volume moment bounds to the real characteristic
function of the total extension and charges. This interface includes the
independent phonon and only needs the ordinary (unwrapped) dual norm. -/
noncomputable section
open Function Real
namespace Orientation

def jointObs (Λ : Region) (s : Edge → ℝ) (h : Face → V) (z : State) :=
  edgeTest (edges Λ) (fun e => s e • dir e) z - faceTest (faces Λ) h z

def JointBound (Λ : Region) (E : Expectation) (K β ε : ℝ) : Prop :=
  ∀ (s : Edge → ℝ) (h : Face → V) (M : ℝ),
    (∀ S : Finset Edge, K / β * (∑ e ∈ S, s e ^ 2) +
      ε / 2 * (∑ e ∈ S, sq (dual h e)) ≤ M) →
    ∀ t : ℝ, exp (-M * t^2) ≤ E (fun z => cos (t * jointObs Λ s h z))

lemma gibbs_congr {Λ : Region} {w : Core} {β : ℝ} {g f : State → ℝ}
    (h : ∀ p : Sample Λ, g (fill Λ 0 p) = f (fill Λ 0 p)) :
    gibbs Λ w β g = gibbs Λ w β f := by
  unfold gibbs resample
  simp_rw [h]

lemma split_observable (Λ : Region) (D : Finset Edge) (G : Edge → V)
    (s : Edge → ℝ) (h : Face → V) (he : ∀ e, cut D G e = s e • dir e + dual h e)
    (p : Sample Λ) : edgeTest D G (fill Λ 0 p) = jointObs Λ s h (fill Λ 0 p) := by
  unfold jointObs edgeTest
  rw [test_restrict D (edges Λ) G _ (inactive_B p),charge_adjoint,sub_neg_eq_add,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [he]
  simp [dot]
  ring

lemma dual_partial (D : Finset Face) (h : Face → V) (S : Finset Edge) :
    ∑ e ∈ S, sq (dual (cut D h) e) ≤ dualSq D h := by
  let R := D.image Prod.fst
  let U := R ∪ R.image (· + a) ∪ R.image (· + b)
  let T' := U ×ˢ (Finset.univ : Finset (Fin 3))
  have hz (x : T) (hx : x ∉ R) (i : Bool) : cut D h (x,i) = 0 := by
    have hn : (x,i) ∉ D := fun hd => hx (Finset.mem_image.mpr ⟨(x,i),hd,rfl⟩)
    simp [cut,hn]
  have hsub : support (fun e => sq (dual (cut D h) e)) ⊆ ↑(S ∪ T') := by
    rintro ⟨x,j⟩ he
    by_contra hn
    have hu : x ∉ U := fun mh => hn (Finset.mem_union_right _
      (Finset.mem_product.mpr ⟨mh,Finset.mem_univ _⟩))
    simp only [U,Finset.mem_union,not_or] at hu
    have ha : x-a ∉ R := fun hh => hu.1.2 (Finset.mem_image.mpr ⟨_,hh,sub_add_cancel _ _⟩)
    have hb : x-b ∉ R := fun hh => hu.2 (Finset.mem_image.mpr ⟨_,hh,sub_add_cancel _ _⟩)
    exact he (by simp [dual,hz x hu.1.1,hz _ ha,hz _ hb])
  change _ ≤ ∑ᶠ e, sq (dual (cut D h) e)
  rw [finsum_eq_sum_of_support_subset _ hsub]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => sq_nonneg' _

variable {Λ : Region} {w : Core} {w₀ β K ε : ℝ}

theorem edge_of_joint (hw : admissibleCore w₀ w) (hb : 0 < β) (hK : 0 ≤ K)
    (he : ε / 2 ≤ K / β) (hj : JointBound Λ (gibbs Λ w β) K β ε) :
    EdgeBound (gibbs Λ w β) (28*K) β := by
  intro D G
  obtain ⟨s,h,hd,hn⟩ := split_test D G
  let M := K / β * (14 * ∑ e ∈ D, sq (G e))
  have hbnd : ∀ S : Finset Edge, K / β * (∑ e ∈ S, s e ^ 2) +
      ε / 2 * (∑ e ∈ S, sq (dual h e)) ≤ M := by
    intro S
    apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right he
      (Finset.sum_nonneg fun e _ => sq_nonneg' (dual h e))))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hn S) (div_nonneg hK hb.le)
  have hc (t : ℝ) : exp (-M*t^2) ≤ gibbs Λ w β (fun z => cos (t * edgeTest D G z)) := by
    apply (hj s h M hbnd t).trans_eq
    apply gibbs_congr
    intro p
    rw [split_observable Λ D G s h hd]
  apply (variance_of_cosine hw hb (Controlled.edge D G) M hc).trans_eq
  unfold M
  ring

theorem order_of_joint (hw : admissibleCore w₀ w) (hb : 0 < β) (hK : 0 ≤ K)
    (he : ε / 2 ≤ K / β) (hj : JointBound Λ (gibbs Λ w β) K β ε) :
    EdgeBound (gibbs Λ w β) (28*K) β ∧ OrientationBound (gibbs Λ w β) (336*K) β := by
  have hd := edge_of_joint hw hb hK he hj
  refine ⟨hd,?_⟩
  rw [show 336*K = 12*(28*K) by ring]
  exact orientation_of_edge hw hb (by positivity) hd

theorem charge_of_joint (hw : admissibleCore w₀ w) (hb : 0 < β) (he : 0 ≤ ε)
    (hj : JointBound Λ (gibbs Λ w β) K β ε) : ChargeBound (gibbs Λ w β) ε := by
  intro D h
  let M := ε / 2 * dualSq D h
  have hc (t : ℝ) : exp (-M*t^2) ≤ gibbs Λ w β (fun z => cos (t * faceTest D h z)) := by
    have hh := hj 0 (cut D h) M (by
      intro S
      simp only [Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
        Finset.sum_const_zero,mul_zero,zero_add]
      exact mul_le_mul_of_nonneg_left (dual_partial D h S) (by positivity)) t
    apply hh.trans_eq
    apply gibbs_congr
    intro p
    have hz (f : Face) (hf : f ∉ faces Λ) : lat (q (fill Λ 0 p) f) = 0 := by
      have hh' := inactive_curl _ (inactive_B p) f hf
      simpa [curl_B] using hh'
    have hq : faceTest D h (fill Λ 0 p) = faceTest (faces Λ) (cut D h) (fill Λ 0 p) :=
      test_restrict D (faces Λ) h _ hz
    simp [jointObs,hq,edgeTest,dot]
  apply (variance_of_cosine hw hb (Controlled.face D h) M hc).trans_eq
  unfold M
  ring

end Orientation

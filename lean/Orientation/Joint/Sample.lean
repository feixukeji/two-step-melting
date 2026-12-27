import Orientation.Joint.Transfer
import Orientation.Joint.Gaussian

/-! Transfer the finite kernel comparison to the actual Gibbs characteristic function. -/
noncomputable section
open MeasureTheory Real
namespace Orientation.Joint
variable {Λ : Region} {w : Core} {β w₀ : ℝ}

def obs (s : Edge → ℝ) (h : Face → V) (p : Sample Λ) := jointObs Λ s h (fill Λ 0 p)

lemma obs_eq (s : Edge → ℝ) (h : Face → V) (p : Sample Λ) :
    obs s h p = (∑ e ∈ edges Λ, s e * elong p e) -
      ∑ f ∈ faces Λ, dot (h f) (lat (charge p f)) := by
  unfold obs jointObs edgeTest faceTest
  congr 1
  exact Finset.sum_congr rfl fun e _ => by simp [elong,P,dot]; ring

lemma obs_sub (s : Edge → ℝ) (h : Face → V) (x y : Sample Λ) :
    obs s h (x-y) = obs s h x - obs s h y := by
  have hd (z u v : V) : dot z (u-v) = dot z u - dot z v := by simp [dot]; ring
  simp only [obs_eq,elong_sub,charge_sub,lat_sub,hd,mul_sub,Finset.sum_sub_distrib]
  ring

lemma truncated_gauge (w : Core) (β : ℝ) (D : Finset T) (m : SiteShift Λ) (p : Sample Λ) :
    truncated Λ w β D (gauge Λ m+p) = truncated Λ w β D p := by
  simp only [truncated,elastic,P,gauge_q,gauge_B]

lemma truncated_inv (hw : admissibleCore w₀ w) (β : ℝ) (n : ℕ) (p : Sample Λ) :
    truncated Λ w β (alphabet n) (-p) = truncated Λ w β (alphabet n) p := by
  have ha (m : T) : atom w β (-m) = atom w β m := by simp [atom,hw.2.2.1]
  simp [truncated,elastic,q_inv,P_inv,alphabet_neg,ha]

theorem sample_comparison (hw : admissibleCore w₀ w) (hb : 0 < β)
    (s : Edge → ℝ) (h : Face → V) (r : ℝ)
    (hc : ∀ n N : ℕ, ∀ p : Fin N → Sample Λ,
      Compare (fun i j => truncated Λ w β (alphabet n) (p i-p j)) (fun i => obs s h (p i)) r) :
    exp (-r) ≤ gibbs Λ w β (fun z => cos (jointObs Λ s h z)) := by
  apply remove_cutoff hw hb
  intro n
  have ho : Controlled Λ (jointObs Λ s h) :=
    (Controlled.edge _ _).sub (Controlled.face _ _)
  have hd := integrable_density Λ 0 0 0 hw hb
  change 0 ≤ ∫ p, truncated Λ w β (alphabet n) p * (cos (obs s h p) - exp (-r)) ∂reference Λ
  apply positive_integral
  · have ht : Measurable (truncated Λ w β (alphabet n)) := by
      simp_rw [funext (truncated_eq Λ w β (alphabet n))]
      exact (measurable_density _ _ _ _ _ _).indicator (retained_measurable _ _)
    exact ht.mul (ho.meas.cos.sub measurable_const)
  · have hi : Integrable (fun p => density Λ w β 0 0 0 p * cos (obs s h p)) (reference Λ) := by
      simpa only [one_mul,obs] using ho.cosine hw hb 1
    have hi₂ := (hi.sub (hd.mul_const (exp (-r)))).indicator (retained_measurable Λ (alphabet n))
    apply hi₂.congr
    exact Filter.Eventually.of_forall fun p => by
      by_cases hq : retained Λ (alphabet n) p <;> simp [truncated_eq,Set.indicator,hq,mul_sub]
  · intro m p
    simp [truncated_gauge,obs,jointObs,edgeTest,faceTest,gauge_B,gauge_q]
  · intro p
    have he : obs s h (-p) = -obs s h p := by
      have he₁ := obs_sub s h p p
      rw [sub_self,sub_self] at he₁
      simpa [he₁] using obs_sub s h 0 p
    rw [he,cos_neg,truncated_inv hw]
  · intro N p
    simpa only [obs_sub] using (hc n N p).test

def onsite (w : Core) (β : ℝ) (D : Finset T) (m : T) :=
  if m ∈ D then atom w β m else 0

theorem sample_core_comparison (hw : admissibleCore w₀ w) (hb : 0 < β)
    (s : Edge → ℝ) (h : Face → V) (d : ℝ)
    (hc : ∀ n N : ℕ, ∀ p : Fin N → Sample Λ,
      Compare (fun i j => ∏ f ∈ faces Λ, onsite w β (alphabet n) (charge (p i) f - charge (p j) f))
        (fun i => ∑ f ∈ faces Λ, -dot (h f) (lat (charge (p i) f))) d) :
    exp (-(d + extensionCost Λ s / (2*β))) ≤
      gibbs Λ w β (fun z => cos (jointObs Λ s h z)) := by
  apply sample_comparison hw hb
  intro n N p
  have hh := (hc n N p).bonds hb (edges Λ) (fun e i => elong (p i) e) s
  convert hh using 1
  · funext i j
    have ht (f : Face) : q (fill Λ 0 (p i - p j)) f = charge (p i) f - charge (p j) f :=
      charge_sub _ _ _
    have he (e : Edge) : P (B (fill Λ 0 (p i - p j))) e = elong (p i) e - elong (p j) e :=
      elong_sub _ _ _
    rw [truncated,mul_comm]
    simp [elastic,ht,he,onsite]; left; ring
  · funext i
    simp [obs_eq,Finset.sum_apply,sub_eq_add_neg,Finset.sum_neg_distrib,add_comm]
  · rfl

end Orientation.Joint

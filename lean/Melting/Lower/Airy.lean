import Melting.Lower.Tests
import Melting.Path
import Melting.Gauge

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

open Orientation.Joint (fieldOf stressOf Jet potentialOf)

lemma dual_eq (h : Face → V) (e : Edge) : dual h e = h (leftFace e) - h (rightFace e) := by
  obtain ⟨x,i⟩ := e
  fin_cases i <;> simp [dual,leftFace,rightFace]

lemma adj {Λ : Region} (h : Face → V) (X : Edge → V)
    (hx : ∀ e, e ∉ edges Λ → X e = 0) :
    ∑ f ∈ faces Λ, dot (h f) (curl X f) = ∑ e ∈ edges Λ, dot (dual h e) (X e) := by
  have hs : Function.HasFiniteSupport X :=
    (edges Λ).finite_toSet.subset fun e he => by_contra fun h' => he (hx _ h')
  have ht := adjoint h hs
  rw [finsum_eq_sum_of_support_subset _ (s := faces Λ) (fun f hf =>
    by_contra fun hn => hf (by simp [inactive_curl _ hx _ hn,dot])),
    finsum_eq_sum_of_support_subset _ (s := edges Λ) (fun e he =>
    by_contra fun hn => he (by simp [hx _ hn,dot]))] at ht
  exact ht

lemma adj_scalar {Λ : Region} (h : Face → ℝ) (s : Edge → ℝ)
    (hs : ∀ e, e ∉ edges Λ → s e = 0) :
    ∑ f ∈ faces Λ, h f * curl s f = ∑ e ∈ edges Λ, dualScalar h e * s e := by
  have he (f : Face) : (curl (fun e => (s e,(0:ℝ))) f).1 = curl s f := by
    unfold curl; split <;> rfl
  simpa only [dot,dual_eq,Prod.fst_sub,he,mul_zero,zero_mul,add_zero,dualScalar] using
    adj (Λ := Λ) (fun f => (h f,0)) (fun e => (s e,0)) (fun e hn => by simp [hs e hn])

def second (H : Face → V) (k : Face → ℝ) (e : Edge) :=
  dualScalar k e - dot (dual H e) (lat (R (head e)))

def liftK (H : Face → V) (k : Face → ℝ) (f : Face) :=
  k f + dot (H f) (lat (R (base f)))

theorem work_identity {Λ : Region} (H : Face → V) (k : Face → ℝ) (X : Edge → V)
    (s : Edge → ℝ) (hx : ∀ e, e ∉ edges Λ → X e = 0) (hs : ∀ e, e ∉ edges Λ → s e = 0) :
    ∑ f ∈ faces Λ, (dot (H f) (localQ X s f) + k f * curl s f) =
    ∑ e ∈ edges Λ, (-dot (dual H e) (X e) + second H (liftK H k) e * s e) := by
  let Y := fun e => X e + s e • lat (R (head e))
  have hy : ∀ e, e ∉ edges Λ → Y e = 0 := fun e hn => by simp [Y,hx e hn,hs e hn]
  have hf (f : Face) : dot (H f) (localQ X s f) + k f * curl s f =
      -dot (H f) (curl Y f) + liftK H k f * curl s f := by
    rw [localQ]
    change dot _ (-curl Y f + _) + _ = _
    simp [dot,liftK]; ring
  simp_rw [hf]
  rw [sum_add_distrib,sum_neg_distrib,adj _ _ hy,adj_scalar _ _ hs,← sum_neg_distrib,
    ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by simp [Y,second,dot]; ring

def psi (χ : T → ℝ) (f : Face) := -√3 * χ (base f)

private lemma vert (χ : T → ℝ) (e : Edge) (f : Face)
    (hf : f = leftFace e ∨ f = rightFace e) :
    liftK (airyField χ) (psi χ) f =
    -√3 * χ (head e) + dot (airyField χ f) (lat (R (head e))) := by
  suffices h : dot (airyField χ f) (lat (R (head e - base f))) =
      √3 * (χ (head e) - χ (base f)) by
    rw [R_sub,lat_sub] at h
    simp only [liftK,psi,dot,Prod.fst_sub,Prod.snd_sub] at h ⊢
    linarith
  rw [lat_R]
  have h : (√3:ℝ) ≠ 0 := by positivity
  obtain ⟨x,j⟩ := e
  rcases hf with rfl|rfl <;> fin_cases j <;>
    simp [head,base,airyField,affineGrad,dot,planeGrad,J,leftFace,rightFace,
      add_right_comm (x-b) a b,show x+b-(x-a+b) = a by abel] <;>
    simp [lat,cart,a,b] <;> field_simp <;> ring

lemma second_airy (χ : T → ℝ) (e : Edge) :
    second (airyField χ) (liftK (airyField χ) (psi χ)) e = 0 := by
  rw [second,dualScalar,vert _ e _ (Or.inl rfl),vert _ e _ (Or.inr rfl),dual_eq]
  simp [dot]; ring

theorem airy {Λ : Region} (χ : T → ℝ) (X : Edge → V)
    (s : Edge → ℝ) (hx : ∀ e, e ∉ edges Λ → X e = 0) (hs : ∀ e, e ∉ edges Λ → s e = 0) :
    ∑ f ∈ faces Λ, (dot (airyField χ f) (localQ X s f) + psi χ f * curl s f) =
    ∑ e ∈ edges Λ, -airyStress χ e * P X e := by
  rw [work_identity _ _ _ _ hx hs]
  apply sum_congr rfl
  intro e _
  rw [second_airy,airy_identity]
  simp [P,dot]; ring

variable [d₀ : Regime]
def charge (z : Config) (f : Face) : Label :=
  (if d₀.scalar then 0 else burgers z f, c z f)
def included (H : Face → V) (f : Face) := if d₀.scalar then H f else 0

lemma local_charge (z : Config) (f : Face) :
    localVec f (charge z f) = if d₀.scalar then 0 else Q z f := by
  cases h : d₀.scalar <;> simp [localVec,arm,charge,Q,h]

theorem read_test {Λ : Region} (w : Jet) (z : Config)
    (hx : ∀ e, e ∉ edges Λ → B z.1 e = 0) (hs : ∀ e, e ∉ edges Λ → z.2 e = 0) :
    probe (faces Λ) (reading w) (charge z) =
      (∑ e ∈ edges Λ, -stressOf w e * P (B z.1) e) -
      ∑ f ∈ faces Λ, dot (included (fieldOf w) f) (lat (Q z f)) := by
  have h := airy (potentialOf w) (B z.1) (fun e => z.2 e) hx
    (fun e hn => by simp [hs _ hn])
  simp_rw [localQ_eq,curl_cast] at h
  rw [show stressOf w = airyStress (potentialOf w) from rfl,← h,← sum_sub_distrib]
  apply sum_congr rfl
  intro f _
  change dot (fieldOf w f) (lat (localVec f (charge z f))) - √3 * (w (base f)).1 * (charge z f).2 = _
  rw [local_charge]
  cases hm : d₀.scalar <;> simp [charge,included,hm,psi,fieldOf,potentialOf,c,dot]; ring
end Melting.Lower

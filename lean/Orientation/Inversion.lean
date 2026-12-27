import Orientation.Gauge

/-! Cell inversion and vanishing linear expectations. -/
noncomputable section
open MeasureTheory
namespace Orientation

variable {w : Core} {w₀ : ℝ} {Λ : Region}

lemma B_inv (p : Sample Λ) (e : Edge) :
    B (fill Λ 0 (-p)) e = -B (fill Λ 0 p) e := by
  have hv (x : T) : u (fill Λ 0 (-p)) x = -u (fill Λ 0 p) x := by
    by_cases h : x ∈ Λ
    · ext <;> simp [u,fill,h,cart] <;> ring
    · simp [u,fill,h,cart]
  simp only [B,d,hv]
  by_cases h : e ∈ edges Λ
  · have hl : lat ((fill Λ 0 (-p)).2 e) = -lat ((fill Λ 0 p).2 e) := by
      ext <;> simp [fill,h,lat,cart] <;> ring
    rw [hl]
    abel
  · simp [fill,h]
    abel

lemma slip_inv (p : Sample Λ) (e : Edge) :
    (fill Λ 0 (-p)).2 e = -(fill Λ 0 p).2 e := by
  by_cases h : e ∈ edges Λ <;> simp [fill,h]

lemma q_inv (p : Sample Λ) (f : Face) :
    q (fill Λ 0 (-p)) f = -q (fill Λ 0 p) f := by
  obtain ⟨x,c⟩ := f
  cases c <;> simp only [q,curl,slip_inv,Bool.false_eq_true,↓reduceIte] <;> abel

lemma P_inv (p : Sample Λ) (e : Edge) :
    P (B (fill Λ 0 (-p))) e = -P (B (fill Λ 0 p)) e := by
  simp [P,B_inv,dot]
  ring

lemma density_inv (hw : admissibleCore w₀ w) (β : ℝ) (p : Sample Λ) :
    density Λ w β 0 0 0 (-p) = density Λ w β 0 0 0 p := by
  let W := fun (k : ENNReal) (u : ℝ) => if k = ⊤ then (0:ℝ) else Real.exp (-β * (u+k.toReal))
  let s := fill Λ 0 (-p)
  let z := fill Λ 0 p
  change W (cores Λ w s) (elastic Λ 0 0 s) = W (cores Λ w z) (elastic Λ 0 0 z)
  congr 1
  · simp [s,z,cores,q_inv,hw.2.2.1]
  · simp [s,z,elastic,P_inv]

theorem odd_mean (hw : admissibleCore w₀ w) (β : ℝ) (g : Sample Λ → ℝ)
    (hinv : ∀ m p, g (gauge Λ m + p) = g p) (hodd : ∀ p, g (-p) = -g p) :
    (∫ p, density Λ w β 0 0 0 p * g p ∂reference Λ) = 0 := by
  have he := gauge_inversion (fun p => density Λ w β 0 0 0 p * g p) (by
    intro m p
    rw [gauge_density,hinv])
  simp_rw [density_inv hw,hodd,mul_neg,integral_neg] at he
  linarith

theorem mean_edge (hw : admissibleCore w₀ w) (β : ℝ) (D : Finset Edge) (G : Edge → V) :
    gibbs Λ w β (edgeTest D G) = 0 := by
  have h := odd_mean hw β (fun p : Sample Λ => edgeTest D G (fill Λ 0 p)) (by
    intro m p
    simp [edgeTest,gauge_B]) (by
    intro p
    unfold edgeTest
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e _
    simp [B_inv,dot]
    ring)
  rw [gibbs,resample,h,zero_div]

end Orientation

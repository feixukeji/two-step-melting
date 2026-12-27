import Melting.SmallFlow

noncomputable section
open Orientation Real Finset
namespace Melting.Hot
open scoped Classical

abbrev Flow := Edge → Label
variable {Λ : Region} {x y : T} {k : V} {a : ℝ}

namespace Current
variable (A : Current Label Λ)

def entry (x y : T) (k : V) (a : ℝ) (z : Flow) :=
  if A.allowed x y k a z then A.weight z else 0
def baseEntry (z : Flow) := if A.allowed 0 0 0 0 z then A.cost z else 0
def partition := ∑' z, A.baseEntry z
def correlation (x y : T) (k : V) (a : ℝ) :=
  (∑' z, A.entry x y k a z) / A.partition

lemma base_nonneg (z) : 0 ≤ A.baseEntry z := by
  unfold baseEntry; split
  · exact prod_nonneg fun _ _ => A.nonneg _ _
  · exact le_rfl

lemma sum_base (h : ∀ e, Summable (A.bare e)) : Summable A.baseEntry := by
  apply summable_of_sum_le A.base_nonneg (c := ∏ e ∈ edges Λ, ∑' z, A.bare e z)
  intro I
  let J := I.filter (A.allowed 0 0 0 0)
  have he : (∑ z ∈ I, A.baseEntry z) = ∑ z ∈ J, (∏ e ∈ edges Λ, A.bare e (z e)) *
      (fun _ : Flow => (1:ℝ)) (off (edges Λ) z) := by simp [J,baseEntry,sum_filter,cost]
  rw [he]
  apply le_trans (split_sum J _ A.bare (fun _ => 1) A.nonneg (fun _ => zero_le_one))
  have hs : J.image (off (edges Λ)) ⊆ {0} := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rw [mem_singleton]; funext e
    by_cases he : e ∈ edges Λ
    · simp [off,he]
    · simp [off,he,(mem_filter.mp hz).2.1 e he]
  have ht : (∑ _z ∈ J.image (off (edges Λ)), (1:ℝ)) ≤ 1 := by
    simpa using sum_le_sum_of_subset_of_nonneg (f := fun _ => (1:ℝ)) hs
      (fun _ _ _ => zero_le_one)
  apply (mul_le_of_le_one_right (prod_nonneg (fun i _ =>
    sum_nonneg fun _ _ => A.nonneg _ _)) ht).trans
  exact prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => A.nonneg _ _)
    (fun i _ => (h i).sum_le_tsum _ (fun _ _ => A.nonneg _ _))

theorem denominator (h : ∀ e, Summable (A.bare e)) : A.Denom A.partition := by
  constructor
  · apply (A.sum_base h).tsum_pos A.base_nonneg (0 : Flow)
    have h₀ : A.allowed 0 0 0 0 0 := by
      refine ⟨fun _ _ => rfl,?_⟩
      intro v t _ _
      simp [work,dot,A.vzero,A.szero]
    simp [baseEntry,h₀,cost,A.bare_zero]
  · intro I hi
    have he : ∀ z ∈ I, A.cost z = A.baseEntry z := fun z hz => by rw [baseEntry,ite_eq_left (hi z hz)]
    rw [sum_congr rfl he]
    exact (A.sum_base h).sum_le_tsum I fun z _ => A.base_nonneg z

lemma comparison (h : ∀ e, Summable (A.bare e)) {U : ℝ}
    (hu : ∀ I : Finset Flow, (∀ z ∈ I, A.allowed x y k a z) → (∑ z ∈ I, A.weight z) ≤ U*A.partition) :
    A.correlation x y k a ≤ U := by
  apply (div_le_iff₀ (A.denominator h).1).mpr
  apply Real.tsum_le_of_sum_le
  · intro z; unfold entry; split
    · exact prod_nonneg fun _ _ => A.shift_nonneg _ _
    · exact le_rfl
  · intro I
    simp only [entry,← sum_filter]
    exact hu _ (fun _ hz => (mem_filter.mp hz).2)

end Current

def IndependentUpper (F : Corr) (k : V) (a : ℝ) (δ : ℝ) :=
  ∃ M : ℕ, ∀ Λ x y, Bulk δ Λ x y →
    ∃ (r : ℝ) (L : Mark Λ) (v : Label → V) (m : Label → ℝ)
      (hv : v 0 = 0) (hm : m 0 = 0),
    0 < r ∧ r ≤ limitScale ∧ L.D.card ≤ M ∧
    F Λ x y ≤ (gaussianCurrent L r v m hv hm).correlation x y k a

theorem expansion_of_independent {F : Corr} {δ : ℝ} (h : IndependentUpper F k a δ) :
    Expansion F k a δ := by
  obtain ⟨M,h⟩ := h
  refine ⟨1/32768,markConstant,M,le_rfl,le_max_left _ _,?_⟩
  intro Λ x y hb
  obtain ⟨r,L,v,m,hv,hm,hr,hr',hM,ht⟩ := h Λ x y hb
  let A := gaussianCurrent L r v m hv hm
  have hs : ∀ e, Summable (A.bare e) := fun _ => coeff_summable hr (hr'.trans scale_le) 0
  exact ⟨A,A.partition,hM,gaussian_small L hr hr' v m hv hm,A.denominator hs,
    fun U hu => ht.trans (A.comparison hs hu)⟩

def IndependentInput : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w E β : ℝ, 0 < w → 0 < E → 0 < β →
    β*(1+E) < ε → ∀ δ, Valid δ →
    IndependentUpper (fun Λ x y => pinned Λ w E β (theta x y)) 0 (2*π) δ ∧
    ∀ v, Wave v → IndependentUpper (fun Λ x y => pinned Λ w E β (pos v x y)) v 0 δ

theorem liquid_of_independent (h : IndependentInput) : H := by
  apply liquid_of_fourier
  obtain ⟨ε,he,h⟩ := h
  refine ⟨ε,he,fun w E β hw hE hb ht δ hd => ?_⟩
  obtain ⟨ha,hv⟩ := h w E β hw hE hb ht δ hd
  exact ⟨expansion_of_independent ha,fun v h => expansion_of_independent (hv v h)⟩

end Melting.Hot

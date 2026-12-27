import Orientation.Joint.Split

/-! A product of disjoint charge factors, including the vacuum constraint
on all unused coordinates. Work throughout with additive group projections. -/
noncomputable section
open Real
open scoped Classical
namespace Orientation.Joint

abbrev Charges := Face → T

def latticeMap : T →+ V := ⟨⟨lat,lat_zero⟩, lat_add⟩

def probe (F : Finset Face) (h : Face → V) : Charges →+ ℝ where
  toFun q := ∑ f ∈ F, -dot (h f) (lat (q f))
  map_zero' := by simp [dot]
  map_add' q p := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ => by simp [dot]; ring

lemma charge_coordinate {a : Charges} (ha : a ≠ 0) : ∃ l : Charges →+ ℤ, l a ≠ 0 := by
  obtain ⟨f,hf⟩ := Function.ne_iff.mp ha
  obtain ⟨l,hl⟩ := project_charge (a f) hf
  exact ⟨l.comp (Pi.evalAddMonoidHom _ f),hl⟩

variable {ι α : Type} [Fintype ι] {k : ι → ι → ℝ} {u : ι → ℝ} {r : ℝ}

lemma Compare.block (h : Compare k u r) (D : Finset α)
    (ρ : α → Charges) (hρ : ∀ a, ρ a ≠ 0) (x : α → ι → Charges)
    (φ : Charges →+ ℝ) (z δ : α → ℝ)
    (hz : ∀ a, |z a| ≤ 1/4)
    (hd : ∀ a, ∃ n : ℤ, φ (ρ a) = δ a + n * (2*π)) :
    Compare (fun i j => k i j * ∏ a ∈ D, triad (ρ a) (z a) (x a i - x a j))
      (u + ∑ a ∈ D, fun i => φ (x a i))
      (r + ∑ a ∈ D, 3/2 * |z a| * δ a ^ 2) := by
  induction D using Finset.induction_on with
  | empty => simpa using h
  | @insert a D ha ih =>
    obtain ⟨l,hl⟩ := charge_coordinate (hρ a)
    obtain ⟨n,hn⟩ := hd a
    have H := ih.cluster (v := fun i => φ (x a i)) (x a) (ρ a) l hl (hz a) (δ a)
      (by
        intro i j b he
        refine ⟨b*n,?_⟩
        rw [← map_sub,he,map_zsmul,hn,zsmul_eq_mul,Int.cast_mul]
        ring)
    simp only [Finset.prod_insert ha,Finset.sum_insert ha]
    convert H using 1
    · funext i j; ring
    · abel
    · ring

variable [Fintype α]

def residue (x : α → Charges →+ Charges) (q : Charges) := q - ∑ a, x a q

def productWeight (ρ : α → Charges) (x : α → Charges →+ Charges) (K : α → ℝ) (q : Charges) :=
  spike 0 (residue x q) * ∏ a, triad (ρ a) (K a) (x a q)

lemma product_compare (ρ : α → Charges) (hρ : ∀ a, ρ a ≠ 0)
    (x : α → Charges →+ Charges) (q : ι → Charges) (φ : Charges →+ ℝ)
    (z δ : α → ℝ) (hz : ∀ a, |z a| ≤ 1/4)
    (hd : ∀ a, ∃ n : ℤ, φ (ρ a) = δ a + n * (2*π)) :
    Compare (fun i j => productWeight ρ x z (q i - q j)) (fun i => φ (q i))
      (∑ a, 3/2 * |z a| * δ a ^ 2) := by
  have h := (start (ι := ι)).vacuum (v := fun i => φ (residue x (q i)))
    (fun i => residue x (q i)) (fun i j he => congrArg φ he)
  have H := h.block Finset.univ ρ hρ (fun a i => x a (q i)) φ z δ hz hd
  simp only [zero_add,one_mul] at H
  convert H using 1
  · funext i j
    have hr : residue x (q i - q j) = residue x (q i) - residue x (q j) := by
      simp only [residue,map_sub,Finset.sum_sub_distrib]
      abel
    simp only [productWeight,hr,map_sub]
  · funext i
    simp [residue,Finset.sum_apply]

lemma product_cases (ρ : α → Charges) (x : α → Charges →+ Charges)
    (K : α → ℝ) (q : Charges) (hq : productWeight ρ x K q ≠ 0) :
    ∃ c : α → ℤ, q = ∑ a, c a • ρ a ∧
      ∀ a, x a q = c a • ρ a ∧ (c a = 0 ∨ c a = 1 ∨ c a = -1) := by
  have hr : residue x q = 0 := by
    by_contra h
    simp [productWeight,spike,h] at hq
  have he (a : α) : ∃ n : ℤ, x a q = n • ρ a ∧ (n = 0 ∨ n = 1 ∨ n = -1) := by
    by_cases h₀ : x a q = 0
    · exact ⟨0,by simp [h₀]⟩
    by_cases hp : x a q = ρ a
    · exact ⟨1,by simp [hp]⟩
    by_cases hn : x a q = -ρ a
    · exact ⟨-1,by simp [hn]⟩
    have hh : triad (ρ a) (K a) (x a q) = 0 := by simp [triad,spike,h₀,hp,hn]
    exact False.elim (hq (by rw [productWeight,Finset.prod_eq_zero (Finset.mem_univ a) hh,mul_zero]))
  choose c hc using he
  exact ⟨c,(sub_eq_zero.mp hr).trans (Finset.sum_congr rfl fun a _ => (hc a).1),hc⟩

def damp (K : α → ℝ) (m : α → ℕ) (β C : ℝ) (a : α) :=
  K a * exp (-β * m a / (4*C))

lemma product_damping (ρ : α → Charges) (hρ : ∀ a, ρ a ≠ 0)
    (x : α → Charges →+ Charges) (K : α → ℝ) (m : α → ℕ) (β C : ℝ)
    (q : Charges) (c : α → ℤ) (hc : ∀ a, x a q = c a • ρ a ∧
      (c a = 0 ∨ c a = 1 ∨ c a = -1)) :
    productWeight ρ x (damp K m β C) q =
      productWeight ρ x K q * exp (-β * (∑ a, (m a:ℝ)*(c a:ℝ)^2) / (4*C)) := by
  rw [productWeight,productWeight,mul_assoc,Finset.mul_sum,Finset.sum_div,exp_sum,
    ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro a _
  rw [(hc a).1]
  rcases (hc a).2 with h|h|h <;>
    simp [h,triad,spike,hρ a,Ne.symm (hρ a),damp] <;> ring

end Orientation.Joint

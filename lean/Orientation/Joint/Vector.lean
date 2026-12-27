import Orientation.Joint.Pair
import Mathlib.Algebra.Group.Torsion

/-! Restrict to a subgroup and pick a single integral coordinate on a cluster. -/
noncomputable section
open MeasureTheory Real
namespace Orientation.Joint

variable {ι : Type} [Fintype ι] {k : ι → ι → ℝ} {u v : ι → ℝ} {r z : ℝ}

lemma Compare.rephase (h : Compare k u r)
    (he : ∀ i j, k i j ≠ 0 → v i - v j = u i - u j) : Compare k v r :=
  h.phase fun i j hij => ⟨0,by simpa using he i j hij⟩

lemma Compare.mask {G : Type} [DecidableEq G] (h : Compare k u r) (m : ι → G) :
    Compare (fun i j => k i j * spike (m j) (m i)) u r := by
  classical
  let c := Fintype.equivFin (Set.range m)
  let w : ι → Set.range m := fun i => ⟨m i,i,rfl⟩
  let p (i : ι) := ((c (w i)).val : ℤ)
  have he (i j : ι) : p i = p j ↔ m i = m j := by
    unfold p
    rw [Int.natCast_inj,Fin.val_inj,c.injective.eq_iff,Subtype.ext_iff]
  have hh : Compare (fun i j => k i j * spike (m j) (m i)) (u+0) (r+0) := by
    apply h.integrate (fun i => (p i:ℝ)) period (fun _ _ => 1) (2*π) (by positivity)
      (fun _ => period_integrable continuous_const) (fun _ _ => one_pos) (by simp)
    intro s i j y
    have H := period_wave y (p i - p j)
    simp only [Int.cast_sub,sub_eq_zero,he] at H
    by_cases hm : m i = m j <;> simpa [spike,hm] using H
  simpa using hh

variable {G : Type} [AddCommGroup G] [IsAddTorsionFree G] [DecidableEq G]

def triad (a : G) (z : ℝ) (x : G) :=
  spike 0 x + z/2 * (spike a x + spike (-a) x)

omit [IsAddTorsionFree G] in
lemma Compare.vacuum (h : Compare k u r) (m : ι → G)
    (hv : ∀ i j, m i = m j → v i = v j) :
    Compare (fun i j => k i j * spike 0 (m i - m j)) (u+v) r := by
  have hh : Compare (fun i j => k i j * spike 0 (m i - m j)) u r := by
    simpa only [spike,sub_eq_zero] using h.mask m
  apply hh.rephase
  intro i j hij
  have h' : m i = m j := by
    by_contra hn
    simp [spike,sub_eq_zero,hn] at hij
  simp [hv i j h']

omit [Fintype ι] in
private lemma triad_project (a : G) (l : G →+ ℤ) (hl : l a ≠ 0)
    (m : ι → G) (i j : ι) (z : ℝ) :
    harmonic (l a) z (l (m i) - l (m j)) *
        spike (l a • m j - l (m j) • a) (l a • m i - l (m i) • a) =
      triad a z (m i - m j) := by
  have he : l a • m i - l (m i) • a = l a • m j - l (m j) • a ↔
      l a • (m i - m j) = l (m i - m j) • a := by
    rw [map_sub,smul_sub,sub_smul]
    constructor <;> intro h <;> rw [← sub_eq_zero] at h ⊢ <;>
      exact Eq.trans (by abel) h
  rw [← map_sub,harmonic,triad]
  simp only [spike,he]
  generalize m i - m j = x
  by_cases h : l a • x = l x • a
  · have h₀ : l x = 0 ↔ x = 0 := by
      refine ⟨fun H => (zsmul_right_inj hl).mp ?_,by rintro rfl; simp⟩
      rw [h,H,zero_smul,smul_zero]
    have hp : l x = l a ↔ x = a :=
      ⟨fun H => (zsmul_right_inj hl).mp (h.trans (by rw [H])),congrArg _⟩
    have hn : l x = -l a ↔ x = -a := by
      refine ⟨fun H => (zsmul_right_inj hl).mp ?_,by rintro rfl; simp⟩
      rw [h,H,neg_smul,smul_neg]
    simp only [h,h₀,hp,hn,↓reduceIte,mul_one]
  · have h₀ : x ≠ 0 := by rintro rfl; simp at h
    have hp : x ≠ a := by rintro rfl; exact h rfl
    have hn : x ≠ -a := by rintro rfl; simp at h
    simp [h,h₀,hp,hn]

theorem Compare.cluster (h : Compare k u r) (m : ι → G) (a : G)
    (l : G →+ ℤ) (hl : l a ≠ 0) (hz : |z| ≤ 1/4) (δ : ℝ)
    (hv : ∀ i j, ∀ n : ℤ, m i - m j = n • a →
      ∃ b : ℤ, v i - v j = n * δ + b * (2*π)) :
    Compare (fun i j => k i j * triad a z (m i - m j)) (u+v)
      (r + 3/2 * |z| * δ^2) := by
  have H := (h.pair (fun i => l (m i)) hl hz δ).mask (fun i => l a • m i - l (m i) • a)
  simp only [mul_assoc,triad_project a l hl m] at H
  rw [mul_assoc (3/2 : ℝ)]
  apply H.phase
  intro i j hij
  obtain ⟨n,hn⟩ : ∃ n : ℤ, m i - m j = n • a := by
    by_cases h₀ : m i - m j = 0
    · exact ⟨0,by simp [h₀]⟩
    by_cases hp : m i - m j = a
    · exact ⟨1,by simp [hp]⟩
    by_cases hm : m i - m j = -a
    · exact ⟨-1,by simp [hm]⟩
    simp [triad,spike,h₀,hp,hm] at hij
  obtain ⟨b,hb⟩ := hv i j n hn
  have he : (l (m i):ℝ) - l (m j) = n * (l a:ℝ) := by
    exact_mod_cast (show l (m i) - l (m j) = n * l a by rw [← map_sub,hn,map_zsmul]; rfl)
  have ht : (l a:ℝ) ≠ 0 := by exact_mod_cast hl
  refine ⟨b,?_⟩
  simp only [Pi.add_apply]
  field_simp
  linarith only [congrArg (fun x => δ*x) he,congrArg (fun x => (l a:ℝ)*x) hb]

end Orientation.Joint

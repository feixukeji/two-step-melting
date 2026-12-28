import Melting.Fine.Formula
import Melting.Fine.Longitudinal

/-! The coefficient in the matrix asymptotic is unique. This identifies
the finite-box series even if the volume limit is specified only on a
punctured neighborhood and extended arbitrarily elsewhere. -/
noncomputable section
open Orientation Filter
open scoped Topology
namespace Melting.Fine

variable {w β χ : ℝ} {L : V → Mat}

/-- The two orientations omit opposite corners of the padded cell square.
With one free site (`n = 0`) there are six faces. -/
lemma box_face_count (x : T) (n : ℕ) : (faces (box x n)).card + 2 = 2*(n+2)^2 := by
  let S := box (x-(1,1)) (n+1) ×ˢ (Finset.univ : Finset Bool)
  let missing : Finset Face := {(x-(1,1),true),(x+((n:ℤ),(n:ℤ)),false)}
  have hd : Disjoint (faces (box x n)) missing := by
    rw [Finset.disjoint_left]
    rintro ⟨y,c⟩
    cases c <;> simp [missing,face_up,face_down,box_mem,Orientation.a,b,Prod.ext_iff] <;> omega
  have he : faces (box x n) ∪ missing = S := by
    ext ⟨y,c⟩
    cases c <;>
      simp [S,missing,face_up,face_down,box_mem,Orientation.a,b,Prod.ext_iff] <;> omega
  have hm : missing.card = 2 := by simp [missing]
  have hs : S.card = 2*(n+2)^2 := by simp [S,box_size,mul_comm]
  rw [← he,Finset.card_union_of_disjoint hd,hm] at hs
  exact hs

lemma component_normalization (hw : 0 < w) (hb : 0 < β)
    (Λ : Region) (k e : V) :
    component (spectrum w β k Λ) e =
      (((moment Λ w β (planeTest Real.cos k e) +
        moment Λ w β (planeTest Real.sin k e)) / Λ.card : ℝ) : ℂ) := by
  rw [← Strain.power_sum hw hb]
  simpa [component,spectrum,realPol,power,avg] using
    spectrum_form Λ k (admissible_quadratic hw) hb (realPol e)

lemma longitudinal_trace {k : V} (hk : k ≠ 0) (w β χ : ℝ) :
    longitudinal w β χ k 0 0 + longitudinal w β χ k 1 1 = ((χ / (β*w) : ℝ) : ℂ) := by
  have hn : Orientation.sq k ≠ 0 := mt sq_eq_zero.mp hk
  simp only [longitudinal,Matrix.of_apply,coord,↓reduceIte,show (1:Axis) ≠ 0 by decide,
    ← Complex.ofReal_add,← mul_add,← add_div]
  change ((χ / (β*w) * (Orientation.sq k / Orientation.sq k) : ℝ) : ℂ) = _
  rw [div_self hn,mul_one]

theorem Formula.unique (h : Formula w β) (hw : 0 < w) (hb : 0 < β)
    (hv : ∀ᶠ k in 𝓝[≠] (0:V), BoxLimit (spectrum w β k) (L k))
    (hd : ∀ i j, Tendsto (fun k => L k i j - longitudinal w β χ k i j)
      (𝓝[≠] (0:V)) (𝓝 0)) : χ = chi w β := by
  have he : ∀ᶠ k in 𝓝[≠] (0:V), L k = bulkSpectrum w β k := by
    filter_upwards [hv] with k hk
    exact tendsto_nhds_unique (hk 0) (h.1 k 0)
  have ht (i : Axis) : Tendsto (fun k => longitudinal w β χ k i i -
      longitudinal w β (chi w β) k i i) (𝓝[≠] (0:V)) (𝓝 0) := by
    have hh := (h.2.1 i i).sub (hd i i)
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [he] with k hk
    simp only [hk,sub_sub_sub_cancel_left]
  have hz : Tendsto (fun _ : V => ((χ / (β*w) : ℝ) : ℂ) - (chi w β / (β*w) : ℝ))
      (𝓝[≠] 0) (𝓝 0) := by
    have hh := (ht 0).add (ht 1)
    rw [zero_add] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with k hk
    rw [sub_add_sub_comm,longitudinal_trace hk,longitudinal_trace hk]
  have eq := sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hz)
  exact (div_left_inj' (mul_pos hb hw).ne').mp (Complex.ofReal_injective eq)

end Melting.Fine

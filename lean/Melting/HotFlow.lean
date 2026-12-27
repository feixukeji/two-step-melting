import Melting.Statement
import Melting.Gauge

noncomputable section
open Orientation Real
namespace Melting.Hot

lemma radius_triangle (x y z : T) : radius x z ≤ radius x y + radius y z := by
  let u := lat x - lat y
  let v := lat y - lat z
  have h : dot u v ≤ √(Orientation.sq u) * √(Orientation.sq v) := by
    rw [← sqrt_mul (sq_nonneg' u)]
    apply le_sqrt_of_sq_le
    unfold Orientation.sq dot
    linarith only [sq_nonneg (u.1*v.2-u.2*v.1)]
  have he : lat x - lat z = u + v := by unfold u v; abel
  unfold radius; rw [he]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  change Orientation.sq (u+v) ≤ (√(Orientation.sq u) + √(Orientation.sq v))^2
  rw [add_sq,sq_sqrt (sq_nonneg' u),sq_sqrt (sq_nonneg' v)]
  have hh : Orientation.sq (u+v) = Orientation.sq u + 2*dot u v + Orientation.sq v := by
    simp [Orientation.sq,dot]; ring
  rw [hh]; linarith

lemma radius_bond (e : Edge) : radius (head e) (tail e) = 1 ∧ radius (tail e) (head e) = 1 := by
  have he : Orientation.sq (dir e) = 1 := by simpa [Orientation.sq,dot,J,add_comm] using dir_unit e
  have he' : lat (head e) - lat (tail e) = dir e := (lat_sub _ _).symm
  unfold radius
  rw [he',he,show lat (tail e) - lat (head e) = -dir e by rw [← he',neg_sub]]
  have hh : Orientation.sq (-dir e) = 1 := by simpa [Orientation.sq,dot] using he
  simp [hh]

def Cross (S : Set T) (e : Edge) := ¬ (tail e ∈ S ↔ head e ∈ S)
def Reaches (Λ : Region) (x y : T) (D : Finset Edge) :=
  ∀ S : Set T, S ⊆ ↑Λ → x ∈ S → y ∉ S → ∃ e ∈ D, Cross S e

/-- A connected path out of the ball crosses each integer level. No edge
can cross two levels. This formulation needs no chosen shortest path. -/
theorem reach_size {Λ : Region} {x y : T} {δ : ℝ} (hd : Valid δ) (hb : Bulk δ Λ x y)
    {D : Finset Edge} (h : Reaches Λ x y D) : δ * radius x y ≤ D.card := by
  by_contra! ht
  let S := fun i : Fin (D.card+1) => {z | radius x z ≤ (i.val : ℝ)}
  have hi (i : Fin (D.card+1)) : (i.val : ℝ) < δ * radius x y :=
    lt_of_le_of_lt (by exact_mod_cast Nat.le_of_lt_succ i.isLt) ht
  have hh (i) : ∃ e : D, Cross (S i) e := by
    have hs : S i ⊆ ↑Λ := fun z hz => by_contra fun hn =>
      (hi i).not_ge ((hb.2.2.1 z hn).trans hz)
    obtain ⟨e,he,hc⟩ := h (S i) hs (by simp [S,radius]) (by
      change ¬ radius x y ≤ _
      exact (hi i).trans_le (mul_le_of_le_one_left (by linarith [hb.2.1]) hd.2) |>.not_ge)
    exact ⟨⟨e,he⟩,hc⟩
  choose e he using hh
  have aux (i j : Fin (D.card+1)) (hlt : i < j) : e i ≠ e j := by
    intro hij
    have h₁ := he i
    rw [hij] at h₁
    have h₂ := he j
    let d := (e j).val
    have h₃ := radius_triangle x (tail d) (head d)
    have h₄ := radius_triangle x (head d) (tail d)
    rw [(radius_bond d).2] at h₃
    rw [(radius_bond d).1] at h₄
    have h₅ : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hlt)
    change ¬(radius x (tail d) ≤ (i.val:ℝ) ↔ radius x (head d) ≤ (i.val:ℝ)) at h₁
    change ¬(radius x (tail d) ≤ (j.val:ℝ) ↔ radius x (head d) ≤ (j.val:ℝ)) at h₂
    apply h₂
    by_cases hl : radius x (tail d) ≤ (i.val:ℝ)
    · exact iff_of_true (by linarith) (by linarith)
    · have hr : radius x (head d) ≤ (i.val:ℝ) := by_contra fun hr => h₁ (iff_of_false hl hr)
      exact iff_of_true (by linarith) (by linarith)
  have hinj : Function.Injective e := fun i j heq =>
    le_antisymm (le_of_not_gt fun h => aux j i h heq.symm) (le_of_not_gt fun h => aux i j h heq)
  simpa using Fintype.card_le_of_injective e hinj

/-- Weak form of the interior frequency equations, allowing arbitrary
real linear combinations of the rows imposed by Haar integration. -/
def work (j : Edge → V) (m : Edge → ℝ) (v : T → V) (t : T → ℝ) (e : Edge) :=
  dot (j e) (d v e - t (tail e) • lat (R (head e-tail e))) -
    m e * (t (head e)-t (tail e))

def Balance (Λ : Region) (D : Finset Edge) (x y : T) (k : V) (a : ℝ)
    (j : Edge → V) (m : Edge → ℝ) :=
  ∀ v : T → V, ∀ t : T → ℝ, (∀ z, z ∉ Λ → v z = 0) → (∀ z, z ∉ Λ → t z = 0) →
    (∑ e ∈ D, work j m v t e) + dot k (v x - v y) + a * (t x - t y) = 0

theorem balanced_reaches {Λ : Region} {D : Finset Edge} {x y : T} {k : V} {a : ℝ}
    {j : Edge → V} {m : Edge → ℝ} (h : Balance Λ D x y k a j m)
    (hne : k ≠ 0 ∨ a ≠ 0) : Reaches Λ x y D := by
  classical
  intro S hs hx hy
  by_contra! hn
  have he (e) (he : e ∈ D) : tail e ∈ S ↔ head e ∈ S := not_not.mp (hn e he)
  let t := fun z => if z ∈ S then a else 0
  let v := fun z => if z ∈ S then k + a • lat (R (z-x)) else 0
  have hw (e) (hd : e ∈ D) : work j m v t e = 0 := by
    by_cases ht : tail e ∈ S
    · have hh := (he e hd).mp ht
      have hR : R (head e-x) - R (tail e-x) = R (head e-tail e) := by rw [← R_sub]; simp
      have hv : d v e = a • lat (R (head e-tail e)) := by
        simp only [d,v,ht,hh,↓reduceIte,add_sub_add_left_eq_sub,← smul_sub,← lat_sub,hR]
      simp [work,hv,t,ht,hh,dot]
    · have hh := mt (he e hd).mpr ht
      simp [work,t,v,d,ht,hh,dot]
  have hh := h v t (fun z hz => by simp [v,mt (@hs z) hz])
    (fun z hz => by simp [t,mt (@hs z) hz])
  have h₀ : R 0 = 0 := by simp [R]
  rw [Finset.sum_eq_zero hw] at hh
  simp [v,t,hx,hy,h₀] at hh
  change Orientation.sq k + a*a = 0 at hh
  obtain ⟨hk,ha⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg' _) (mul_self_nonneg _)).mp hh
  exact hne.elim (fun hn => hn (sq_eq_zero.mp hk)) (fun hn => hn (mul_self_eq_zero.mp ha))

end Melting.Hot

import Melting.Upper.Dyadic

/-! The full exponential bound on the original pinned-disclination
correlation. Only angular truncation is needed for the other half of U. -/
noncomputable section
open Orientation Real
namespace Melting
open Upper

namespace Upper
theorem dyadic_parameters (K tmin : ℝ) (B : ℝ → ℝ) :
    ∃ t C : ℝ, ∃ d : ℕ, tmin ≤ t ∧ B t ≤ (((2^d:ℕ)^2:ℕ):ℝ) ∧
      Parameters K t C ((2^d)^2) := by
  obtain ⟨T,hT,he⟩ := choose_heat activity activity_pos
  let t := max T tmin
  have ht : 0 < t := by unfold t; linarith [le_max_left T tmin]
  obtain ⟨C,hC,N,hll⟩ := tilted_local_limit K 3 (by norm_num)
  have hw := width_pos K
  have ha := activity_pos
  let S := max (N:ℝ) (max (48*t*tiltCost K)
    (max (2/width K) (10*C*edgeConst t^3/activity^3)))
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (max (B t) S) (by norm_num : (1:ℝ) < 4)
  have heq : (((2^d:ℕ)^2:ℕ):ℝ) = 4^d := by
    push_cast
    rw [← pow_mul,mul_comm, pow_mul]; norm_num
  rw [← heq] at hd
  obtain ⟨hb,hs⟩ := max_le_iff.mp hd.le
  obtain ⟨hN,hR⟩ := max_le_iff.mp hs
  obtain ⟨hr,hR⟩ := max_le_iff.mp hR
  obtain ⟨hd,hf⟩ := max_le_iff.mp hR
  refine ⟨t,C,d,le_max_right _ _,hb,⟨ht,hC,by positivity,hr,?_,he t (le_max_left _ _),?_,?_⟩⟩
  · rwa [div_le_iff₀ (by positivity),mul_comm,← div_le_iff₀ hw]
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (activity^3)]
    exact (div_le_iff₀ (by positivity)).mp hf
  · exact fun κ hk hu => (hll _ (by exact_mod_cast hN) κ hk hu).1

def ceiling (d : ℕ) (t : ℝ) := min (Gaussian.gamma t) 2 / Block.price d

theorem ceiling_pos (d : ℕ) {t : ℝ} (ht : 0 < t) : 0 < ceiling d t :=
  div_pos (lt_min (Gaussian.gamma_pos ht) (by norm_num)) (Block.price_pos d)

theorem position_bound {K₀ K β δ t C : ℝ} {d : ℕ}
    (H : Parameters (1+K₀) t C ((2^d)^2)) (hk : 0 < K) (hu : K ≤ K₀)
    (hb : 0 < β) (hc : β ≤ ceiling d t) (hd : Valid δ) (v : V) (hv : Wave v) :
    ExpUpper (Bulk δ) (Gv₀ (K/β) β v) := by
  refine transfer_exp (L := 2^d) (m₀ := 10) (by positivity) hd.1
    (fun Λ x y => gibbs_bounded (div_pos hk hb) hb Λ (position v x y)
      (fun _ => abs_cos_le_one _)) (by norm_num : (0:ℝ) < 1/8)
      (by norm_num : (0:ℝ) < 7) ?_
  intro Λ x y hxy m he hm
  have h := Block.dyadic hk hb (Gaussian.gamma_pos H.ht)
    ((le_div_iff₀ (Block.price_pos d)).mp hc) hd hxy hm he
  exact (h.1 v hv).trans
    (coarse_position (by linarith : 1 ≤ 1+K) (by linarith : 1+K ≤ 1+K₀) H (by omega) hv)

theorem angle_bound {K β δ t α : ℝ} {d : ℕ} (ht : 0 < t) (hk : 0 < K)
    (hb : 0 < β) (hc : β ≤ ceiling d t) (hd : Valid δ) (ha : α ≠ 0)
    (h : ShiftBound (2^d) (Gaussian.gamma t) K α) :
    PowUpper (Bulk δ) (Gα₀ (K/β) β α) := by
  obtain ⟨M,a,hM,ht',m₀,hb'⟩ := h.decay (by positivity) ha
  refine transfer_pow (L := 2^d) (m₀ := max 10 m₀) (by positivity) hd.1
    (fun Λ x y => gibbs_bounded (div_pos hk hb) hb Λ
      (fun s => cos (α * (omega x s - omega y s))) (fun _ => abs_cos_le_one _))
    hM ht' (le_trans (by decide : 1 ≤ (10:ℕ)) (le_max_left _ _)) ?_
  intro Λ x y hxy m he hm
  obtain ⟨hm,hm'⟩ := max_le_iff.mp hm
  exact ((Block.dyadic hk hb (Gaussian.gamma_pos ht)
    ((le_div_iff₀ (Block.price_pos d)).mp hc) hd hxy hm he).2 α).trans (hb' m hm')

end Upper

theorem positionUpper : PositionUpper := by
  intro K₀ _
  obtain ⟨t,C,d,_,_,H⟩ := dyadic_parameters (1+K₀) 1 (fun _ => 0)
  exact ⟨ceiling d t,ceiling_pos d H.ht,fun K hk hu β hb hc δ hd =>
    position_bound H hk hu hb hc hd⟩

/-- This permits the angular argument to require a further increase of
the smoothing time and then of the side, in that order. -/
def AngularInput : Prop :=
  ∀ K₀ : ℝ, 0 < K₀ → ∃ tmin : ℝ, ∃ B : ℝ → ℝ,
    ∀ t C : ℝ, ∀ d : ℕ, tmin ≤ t → B t ≤ (((2^d:ℕ)^2:ℕ):ℝ) →
      Parameters (1+K₀) t C ((2^d)^2) →
        ∀ K, 0 < K → K ≤ K₀ → ∀ α, α ≠ 0 → ShiftBound (2^d) (Gaussian.gamma t) K α

theorem u_of_angular (h : AngularInput) : U := by
  intro K₀ h₀
  obtain ⟨tmin,B,h⟩ := h K₀ h₀
  obtain ⟨t,C,d,h₁,h₂,H⟩ := dyadic_parameters (1+K₀) tmin B
  refine ⟨ceiling d t,ceiling_pos d H.ht,?_⟩
  intro K hk hu β hb hc δ hd
  exact ⟨position_bound H hk hu hb hc hd,fun α ha =>
    angle_bound H.ht hk hb hc hd ha (h t C d h₁ h₂ H K hk hu α ha)⟩

theorem u_of_shift (h : Truncation) : U := by
  apply u_of_angular
  intro K₀ h₀
  exact ⟨0,fun _ => 0,fun t C d _ _ H =>
    angular_of_truncation h K₀ t C h₀ (2^d) (by positivity) H⟩

end Melting

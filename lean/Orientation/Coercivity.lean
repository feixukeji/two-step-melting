import Orientation.Geometry

/-! Finite-volume coercivity on incident bonds. Constants here may depend on the region. -/
noncomputable section
open Real
namespace Orientation

abbrev BondArray (Λ : Region) := ↥(edges Λ) → V

def embed {Λ : Region} (X : BondArray Λ) (e : Edge) :=
  if h : e ∈ edges Λ then cart (X ⟨e,h⟩) else 0

def quad (Λ : Region) (X : Edge → V) :=
  (∑ e ∈ edges Λ, P X e ^ 2) + ∑ f ∈ faces Λ, sq (curl X f)

lemma cart_eq_zero {z : V} (h : cart z = 0) : z = 0 := by
  have h₂ := congrArg Prod.snd h
  have h₁ := congrArg Prod.fst h
  have hp : (√3 : ℝ) ≠ 0 := by positivity
  simp [cart, hp] at h₂
  simp [cart,h₂] at h₁
  exact Prod.ext h₁ h₂

lemma quad_nonneg (Λ : Region) (X : Edge → V) : 0 ≤ quad Λ X :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg' _)

lemma quad_zero {Λ : Region} {X : BondArray Λ} (hx : quad Λ (embed X) = 0) : X = 0 := by
  have hz (e : Edge) (he : e ∉ edges Λ) : embed X e = 0 := by simp [embed,he]
  unfold quad at hx
  obtain ⟨hp,hc⟩ := (add_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg' _)).mp hx
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hp
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg' _).mp hc
  have hem : embed X = 0 := by
    apply rigid (edges Λ) _ hz
    · intro e
      by_cases he : e ∈ edges Λ
      · simpa using h₁ e he
      · simp [P, hz e he, dot]
    · intro f
      by_cases hf : f ∈ faces Λ
      · exact sq_eq_zero.mp (h₂ f hf)
      · exact inactive_curl _ hz f hf
  funext i
  apply cart_eq_zero
  simpa [embed,i.property] using congrFun hem i.val

lemma quad_smul (Λ : Region) (r : ℝ) (X : BondArray Λ) :
    quad Λ (embed (r • X)) = r^2 * quad Λ (embed X) := by
  have he : embed (r • X) = r • embed X := by
    funext e
    by_cases h : e ∈ edges Λ
    · ext <;> simp [embed,h,cart] <;> ring
    · simp [embed,h]
  have hc (f : Face) : curl (r • embed X) f = r • curl (embed X) f := by
    simp only [curl,Pi.smul_apply]
    split <;> simp [smul_add,smul_sub]
  rw [he]
  unfold quad
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    simp [P,dot]
    ring
  · apply Finset.sum_congr rfl
    intro f _
    rw [hc]
    simp [sq,dot]
    ring

lemma continuous_quad (Λ : Region) : Continuous fun X : BondArray Λ => quad Λ (embed X) := by
  have he (e : Edge) : Continuous fun X : BondArray Λ => embed X e := by
    unfold embed
    split
    · unfold cart
      fun_prop
    · exact continuous_const
  have hc (f : Face) : Continuous fun X : BondArray Λ => curl (embed X) f := by
    simp only [curl]
    split <;> fun_prop
  unfold quad sq P dot
  fun_prop

theorem coercive (Λ : Region) : ∃ c : ℝ, 0 < c ∧
    ∀ X : BondArray Λ, c * ‖X‖^2 ≤ quad Λ (embed X) := by
  obtain ⟨c,hc,hm⟩ := (isCompact_sphere (0 : BondArray Λ) 1).exists_forall_le'
    (continuous_quad Λ).continuousOn (a := 0) (by
      intro X hx
      apply lt_of_le_of_ne (quad_nonneg _ _)
      intro he
      have := quad_zero he.symm
      simp [this] at hx)
  refine ⟨c,hc,fun X => ?_⟩
  by_cases hx : X = 0
  · simpa [hx] using quad_nonneg Λ (embed X)
  have hn := norm_ne_zero_iff.mpr hx
  have h := hm (‖X‖⁻¹ • X) (by
    simp [norm_smul, hn])
  rw [quad_smul,inv_pow,inv_mul_eq_div] at h
  exact (le_div_iff₀ (by positivity)).mp h

def asReal {Λ : Region} (m : Slip Λ) : BondArray Λ := fun i => ((m i).1,(m i).2)

lemma asReal_norm {Λ : Region} (m : Slip Λ) : ‖asReal m‖ = ‖m‖ := by
  have hh (i) : ‖asReal m i‖ = ‖m i‖ := by simp [asReal,Prod.norm_def, Int.norm_eq_abs]
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (hh i).le.trans (norm_le_pi_norm _ i)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (hh i).ge.trans (norm_le_pi_norm _ i)

lemma embed_slip (Λ : Region) (s : State) (p : Sample Λ) :
    embed (asReal p.1) = B (fill Λ s (0,p.2)) - B (fill Λ s p) := by
  funext e
  by_cases h : e ∈ edges Λ
  · simp [embed, B, d, u, fill, h, asReal, lat, cart]
  · simp [embed, B, d, u, fill, h]

/-- Penalty with imposed strain and with unit coefficient on squared charges. -/
def penalty (Λ : Region) (F : Strain) (t : ℝ) (s : State) :=
  2 * elastic Λ F t s + ∑ f ∈ faces Λ, sq (lat (q s f))

lemma penalty_pair (Λ : Region) (F : Strain) (t : ℝ) (s s' : State) :
    quad Λ (B s - B s') ≤ 2 * penalty Λ F t s + 2 * penalty Λ F t s' := by
  have hc (f : Face) : curl (B s - B s') f = -lat (q s f) - -lat (q s' f) := by
    rw [← curl_B, ← curl_B]
    simp only [curl,Pi.sub_apply]
    split <;> abel
  unfold quad penalty elastic
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    mul_add, mul_add, add_add_add_comm (2 * _) (2 * _)]
  apply add_le_add
  · rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    have he : P (B s - B s') e = (P (B s) e + t * strain F e) -
        (P (B s') e + t * strain F e) := by simp [P,dot]; ring
    rw [he]
    nlinarith [sq_nonneg ((P (B s) e + t * strain F e) + (P (B s') e + t * strain F e))]
  · rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro f _
    rw [hc]
    generalize lat (q s f) = v
    generalize lat (q s' f) = w
    simp [sq,dot]
    nlinarith [sq_nonneg (v.1+w.1),sq_nonneg (v.2+w.2)]

lemma norm_cell {Λ : Region} {z : Disp Λ} (hz : z ∈ cell Λ) : ‖z‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := hz i
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h₁,abs_of_nonneg h₃]
  exact max_le h₂.le h₄.le

lemma continuous_B (Λ : Region) (s : State) (m : Slip Λ) (e : Edge) :
    Continuous fun z : Disp Λ => B (fill Λ s (m,z)) e := by
  have hu (x : T) : Continuous fun z : Disp Λ => u (fill Λ s (m,z)) x := by
    simp only [u,fill,cart]
    split <;> fun_prop
  exact ((hu (head e)).sub (hu (tail e))).sub (continuous_const (y := lat ((fill Λ s (m,0)).2 e)))

lemma continuous_penalty (Λ : Region) (s : State) (F : Strain) (t : ℝ) (m : Slip Λ) :
    Continuous fun z : Disp Λ => penalty Λ F t (fill Λ s (m,z)) := by
  have he := continuous_B Λ s m
  unfold penalty elastic P dot
  apply Continuous.add
  · apply continuous_const.mul
    apply Continuous.div_const
    apply continuous_finsetSum
    intro i _
    exact (((continuous_const.mul (he i).fst).add (continuous_const.mul (he i).snd)).add
      continuous_const).pow 2
  · exact continuous_const (y := ∑ f ∈ faces Λ, sq (lat (q (fill Λ s (m,0)) f)))

theorem penalty_lower (Λ : Region) (s : State) (F : Strain) (t : ℝ) :
    ∃ c K : ℝ, 0 < c ∧ ∀ p : Sample Λ, p.2 ∈ cell Λ →
      c * ‖p.1‖^2 - K ≤ penalty Λ F t (fill Λ s p) := by
  obtain ⟨c,hc,hmin⟩ := coercive Λ
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : Disp Λ) 1).exists_bound_of_continuousOn
    (continuous_penalty Λ s F t 0).continuousOn
  refine ⟨c/2,K,by positivity,fun p hp => ?_⟩
  have h := hmin (asReal p.1)
  rw [asReal_norm, embed_slip Λ s p] at h
  have h' := h.trans (penalty_pair Λ F t _ _)
  have hb := hK p.2 (by simpa using norm_cell hp)
  linarith [le_trans (le_abs_self _) (show |penalty Λ F t (fill Λ s (0,p.2))| ≤ K from hb)]

end Orientation

import Melting.Upper.FaceChange

/-! Local Legendre estimates. In the non-logarithmic part of the
scalar factor the only unbounded first variation is the real tilt at
the base point. It will be paired with a purely imaginary increment. -/
noncomputable section
open Orientation Real Finset
namespace Melting.Upper

lemma bil_bound (u v : CV) : ‖bil u v‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  rw [bil,two_mul,add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul (norm_fst_le _) (norm_fst_le _) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le _) (norm_snd_le _) (norm_nonneg _) (norm_nonneg _))

lemma gram_bound (u v : CV) : ‖gram u v‖ ≤ 3 * ‖u‖ * ‖v‖ := by
  apply (norm_add_le _ _).trans
  rw [norm_div,Complex.norm_ofNat]
  have he := bil_bound u (v.2,v.1)
  rw [show ‖(v.2,v.1)‖ = ‖v‖ by simp [Prod.norm_def,max_comm]] at he
  unfold bil at he
  dsimp only at he
  linarith only [he,bil_bound u v]

lemma gram_symm (u v : CV) : gram u v = gram v u := by unfold gram bil; ring
lemma gram_sub (u v w : CV) : gram (u-v) w = gram u w - gram v w := by
  simp [gram,bil]; ring
lemma bil_sub (u v w : CV) : bil u (v-w) = bil u v - bil u w := by
  simp [bil]; ring
lemma bil_sub_left (u v w : CV) : bil (u-v) w = bil u w - bil v w := by
  simp [bil]; ring
lemma bil_smul (u v : CV) (z : ℂ) : bil u (z • v) = z*bil u v := by
  simp [bil]; ring

def legCost (K : ℝ) := 2 * momentBound (tailConst K) * (tiltCost K)^2 + 4 * tiltCost K

lemma legCost_pos (K : ℝ) : 0 < legCost K := by
  have h : 0 < momentBound (tailConst K) := massBound_pos _
  have := tilt_pos K
  unfold legCost; positivity

variable {κ K : ℝ} (hk : 1 ≤ κ) (hu : κ ≤ K) {n : ℕ}

lemma chart_newton (g : V) (c : Chart κ K g) {d : CV} (hd : ‖d‖ ≤ chartRadius K) :
    ‖c.h d-liftR g‖ ≤ newtonRadius (atomConst K) (tailConst K) := by
  have h : ‖d‖ ≤ newtonRadius (atomConst K) (tailConst K) * atomConst K / 16 :=
    (hd.trans (min_le_left _ _)).trans (min_le_right _ _)
  apply (c.bound d hd).trans
  rw [tiltCost,div_mul_eq_mul_div,div_le_iff₀ (atom_pos K)]
  linarith

theorem legendre_cost (hn : 0 < n) {q : CV} {x : V}
    (hh : ‖q-liftR x‖ ≤ 2) (hw : 2/(n:ℝ) ≤ width K) :
    ‖-legendre hk hu n q + legendre hk hu n (liftR x) +
        bil (tilt hk hu (average n (liftR x))) (q-liftR x)‖ ≤
      legCost K * ‖q-liftR x‖^2 := by
  let g := inverseMean hk ((n:ℝ)⁻¹ • x)
  obtain ⟨c⟩ := chart_exists hk hu g
  have he : (n:ℝ) • mean κ g = x := by
    unfold g; rw [inverse_mean,smul_inv_smul₀ (by positivity)]
  let d := average n q - liftR (mean κ g)
  have hd : ‖d‖ = ‖q-liftR x‖/n := by unfold d; rw [average_delta hn,delta_norm,he]
  have hs : ‖d‖ ≤ chartRadius K / 3 := by
    rw [hd]
    apply (div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)).trans
    unfold width at hw; linarith [chart_pos K]
  have hs' : ‖d‖ ≤ chartRadius K := hs.trans (by linarith [chart_pos K])
  have ht : tilt hk hu (average n q) = c.h d := by
    rw [tilt,globalChart_eq hk hu c hs]; rfl
  have hl : logMoment hk hu n q = localEll κ g (c.h d) := by
    rw [logMoment,globalChart_eq hk hu c hs]; exact c.cumulant d
  have ht₀ : tilt hk hu (average n (liftR x)) = liftR g := by rw [avg_lift,tilt_real]
  have hl₀ : logMoment hk hu n (liftR x) = localEll κ g (liftR g) := by
    rw [logMoment,avg_lift,globalChart_real,localEll_real hk]
  have hc := chart_newton g c hs'
  have H := law_envelope hk hu g
  have hq := remLog_quad hk hu g n (hc.trans (min_le_left _ _))
    (newton_mass H.atom_le_one hc)
  rw [he] at hq
  have hpos : (0:ℝ) < n := by positivity
  have hM : 0 < momentBound (tailConst K) := massBound_pos _
  have hB := tilt_pos K
  have hbound := c.bound d hs'
  rw [hd] at hbound
  have h1 : ‖remLog n (localEll κ g) x (liftR g) (c.h d)‖ ≤
      2*momentBound (tailConst K)*tiltCost K^2*‖q-liftR x‖^2 := by
    apply hq.trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hbound 2)
      (show 0 ≤ 2*momentBound (tailConst K) by positivity)) hpos.le).trans
    rw [mul_pow,div_pow]
    have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    field_simp
    exact le_mul_of_one_le_left (sq_nonneg _) hn1
  have h2 : ‖bil (c.h d - liftR g) (q-liftR x)‖ ≤ 4*tiltCost K*‖q-liftR x‖^2 := by
    apply (bil_bound _ _).trans
    have hbest := hbound.trans (mul_le_mul_of_nonneg_left
      (div_le_self (norm_nonneg _) (show 1 ≤ (n:ℝ) by exact_mod_cast hn)) hB.le)
    linarith only [mul_le_mul_of_nonneg_right hbest (norm_nonneg (q-liftR x)),
      show 0 ≤ tiltCost K * ‖q-liftR x‖^2 by positivity]
  rw [legendre,legendre,ht,hl,ht₀,hl₀]
  rw [show -(bil (c.h d) q - (n:ℂ)*localEll κ g (c.h d)) +
      (bil (liftR g) (liftR x) - n*localEll κ g (liftR g)) +
      bil (liftR g) (q-liftR x) =
      remLog n (localEll κ g) x (liftR g) (c.h d) -
        bil (c.h d-liftR g) (q-liftR x) by
    simp [remLog,bil,pair,liftR]; ring]
  apply (norm_sub_le _ _).trans
  rw [legCost,add_mul]
  exact add_le_add h1 h2

end Melting.Upper

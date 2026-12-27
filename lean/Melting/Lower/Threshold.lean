import Melting.Lower.Hex
import Melting.Lower.Angle

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

variable {n : ℕ} {t w E β : ℝ}

lemma choose_radius (x : ℝ) (hx : 0 ≤ x) :
    ∃ a : ℕ, x ≤ (2:ℝ)^a ∧ (a:ℝ) ≤ 1 + log (2+x) / log 2 := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hlog : 0 ≤ log (2+x) := log_nonneg (by linarith)
  by_cases h : 1 ≤ x
  · obtain ⟨a,ha,ha'⟩ := exists_nat_pow_near h (show (1:ℝ) < 2 by norm_num)
    refine ⟨a+1,ha'.le,?_⟩
    have hl := log_le_log (show 0 < (2:ℝ)^a by positivity)
      (ha.trans (show x ≤ 2+x by linarith))
    rw [log_pow] at hl
    have hh := (le_div_iff₀ h₂).mpr hl
    push_cast
    linarith
  · exact ⟨0,by simpa using (le_of_not_ge h : x ≤ 1),by simp; positivity⟩

def logCost (t : ℝ) (n : ℕ) :=
  coreMin t n 0 + (2704+t)*76*(1+1/log 2)

lemma logCost_pos (ht : 8 ≤ t) (n : ℕ) : 0 < logCost t n := by
  have := coreMin_pos ht n 0
  have : 0 < t := by linarith
  have : 0 < log 2 := log_pos (by norm_num)
  unfold logCost
  positivity

lemma scalar_core (ht : 8 ≤ t) (n a : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (ha : (a:ℝ) ≤ 1 + log (2+x) / log 2) :
    coreMin t (n+a) a ≤ logCost t n * (1+log (2+x)) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hlog : 0 ≤ log (2+x) := log_nonneg (by linarith)
  have hp : 0 < (2704+t)*76 := by linarith
  have hh : coreMin t (n+a) a = coreMin t n 0 + (2704+t)*76*a := by
    unfold coreMin; push_cast; ring
  rw [hh,logCost]
  have h : (a:ℝ) ≤ (1+1/log 2)*(1+log (2+x)) := by
    apply ha.trans
    rw [add_mul,one_mul,mul_add,one_div,mul_one,div_eq_mul_inv]
    linarith [inv_pos.mpr h₂]
  rw [add_mul (coreMin t n 0),mul_assoc ((2704+t)*76)]
  exact add_le_add (le_mul_of_one_le_right (coreMin_pos ht n 0).le (by linarith))
    (mul_le_mul_of_nonneg_left h hp.le)

theorem hex_at (hn : Orientation.Joint.wide n) (ht : 8 ≤ t)
    (hw : 0 < w) (hE : 0 < E) (hb : 0 < β)
    (hk : target t ≤ β*w)
    (hd : logCost t n * (1+log (2+√(target t/β))) ≤ β*E)
    (δ : ℝ) : PowLower (Bulk δ) (Gθ w E β) := by
  obtain ⟨a,ha,h'⟩ := choose_radius _ (sqrt_nonneg (target t/β))
  let regime : Regime := ⟨true,a⟩
  have hc : Cold (n+a) t w E β := by
    refine ⟨ht,wide_add hn,hb,hw,hE,?_,hk,(fun h => by cases h),
      (scalar_core ht n a (sqrt_nonneg _) h').trans hd⟩
    have hs := pow_le_pow_left₀ (sqrt_nonneg _) ha 2
    rw [sq_sqrt (div_nonneg (target_pos ht).le hb.le),div_le_iff₀ hb,mul_comm] at hs
    exact hs
  exact hex_pow rfl hc δ

def solidThreshold (t : ℝ) (n : ℕ) :=
  max (max 1 (4 * angleCost)) (max (target t) (coreMin t n 0))
lemma solidThreshold_pos (t : ℝ) (n : ℕ) : 0 < solidThreshold t n :=
  lt_max_of_lt_left (lt_max_of_lt_left one_pos)

lemma solid_parameters (hb : 0 < β)
    (hs : solidThreshold t n ≤ β * min 1 (min w E)) :
    1 ≤ β ∧ 4*angleCost ≤ β ∧ target t ≤ β ∧ target t ≤ β*w ∧
    coreMin t n 0 ≤ β*w ∧ coreMin t n 0 ≤ β*E := by
  have h₁ := hs.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hb.le)
  rw [mul_one] at h₁
  have h₂ := hs.trans (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (min_le_left _ _)) hb.le)
  have h₃ := hs.trans (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (min_le_right _ _)) hb.le)
  simp only [solidThreshold,max_le_iff] at h₁ h₂ h₃
  exact ⟨h₁.1.1,h₁.1.2,h₁.2.1,h₂.2.1,h₂.2.2,h₃.2.2⟩

lemma choose_t : ∃ t : ℝ, 8 ≤ t ∧ chargeCost t * angleCost ≤ 1/4 := by
  let t := 8 + 8 * 2613600 * angleCost
  refine ⟨t,by unfold t; linarith [angleCost_pos],?_⟩
  rw [chargeCost,neg_div,exp_neg]
  have hh : 4 * 2613600 * angleCost ≤ exp (t/2) := by
    apply le_trans _ (add_one_le_exp _)
    unfold t; linarith
  field_simp
  linarith only [hh]

lemma angle_lower (hb : 0 < β) (hβ : 4*angleCost ≤ β)
    (ht : chargeCost t * angleCost ≤ 1/4) :
    1/2 ≤ exp (-((chargeCost t + 1/β)*angleCost)) := by
  apply le_trans _ (add_one_le_exp _)
  have h : 1/β*angleCost ≤ 1/4 := by field_simp; linarith
  linarith

lemma solid_upper (hpin : Pinning) (hw : 0 < w) (hE : 0 < E)
    (hb : 0 < β) (hβ : 1 ≤ β) {δ : ℝ} (hd : Valid δ) {v : V} (hv : Wave v) :
    PowUpper (Bulk δ) (Gv w E β v) := by
  have hs : 0 < Orientation.sq v := lt_of_le_of_ne (sq_nonneg' v)
    fun h => hv.2 (sq_eq_zero.mp h.symm)
  refine ⟨upperK δ v,(1/600:ℝ)*Orientation.sq v/β,exp_pos _,by positivity,?_⟩
  intro Λ x y hxy
  apply ((hpin _ _ _ hw hE hb Λ hxy.1 x y).2 v hv).trans
  rw [← neg_div,← neg_mul]
  exact position_upper_left (admissible_quadratic hw) hβ hv.1 hv.2 hxy.2.1 hd.1 hxy.2.2.1

theorem lower_of_pinning (hp : Pinning) : L := by
  obtain ⟨n,hn⟩ := Orientation.Joint.exists_wide
  obtain ⟨t,ht,ht'⟩ := choose_t
  refine ⟨target t,logCost t n,solidThreshold t n,target_pos ht,logCost_pos ht _,
    solidThreshold_pos _ _,?_⟩
  intro w E β hw hE hb
  refine ⟨fun hk hd δ _ => hex_at hn ht hw hE hb hk hd δ,?_⟩
  intro hs
  obtain ⟨hβ,ha,hb',hk,hw',hd⟩ := solid_parameters hb hs
  let regime : Regime := ⟨false,0⟩
  have hc : Cold n t w E β := by
    refine ⟨ht,?_,hb,hw,hE,?_,hk,fun _ => hw',hd⟩
    · exact wide_add hn
    · change target t ≤ β * (1:ℝ)^2
      simpa
  have hl := angle_lower hb ha ht'
  refine ⟨fun Λ hΛ x _ => hl.trans (solid_single rfl hΛ hc x),?_⟩
  intro δ hδ
  refine ⟨fun Λ x y hxy => hl.trans (solid_pair rfl hxy.1 hc x y),?_⟩
  intro v hv
  have hv' : 0 < Orientation.sq v := lt_of_le_of_ne (sq_nonneg' v)
    fun h => hv.2 (sq_eq_zero.mp h.symm)
  have hct := chargeCost_pos t
  refine ⟨⟨1,(chargeCost t + 1/β)*(512*Orientation.sq v),one_pos,by positivity,?_⟩,
    solid_upper hp hw hE hb hβ hδ hv⟩
  intro Λ x y hxy
  rw [one_mul,rpow_def_of_pos (by linarith [hxy.2.1] : 0 < 2+radius x y)]
  apply le_trans _ (solid_position rfl hxy.1 hc x y hv.1)
  unfold pathLoss
  exact le_of_eq (congrArg exp (by ring))
end Melting.Lower

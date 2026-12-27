import Melting.Sector
import Melting.Boundary
import Melting.Pinning

/-! Assembly of the three intervals. U, L, H and Volume are independent of
one another. Comparisons collects the inequalities of §3. -/
noncomputable section
open Orientation Real
namespace Melting

lemma hexatic_of_pinning {w E β δ : ℝ} (hw : 0 < w) (hE : 0 < E) (hb : 0 < β)
    (hp : Pinning) (hl : PowLower (Bulk δ) (Gθ w E β))
    (hu : (∀ v, Wave v → ExpUpper (Bulk δ) (Gv₀ w β v)) ∧
      ∀ α, α ≠ 0 → PowUpper (Bulk δ) (Gα₀ w β α)) :
    Hexatic (Bulk δ) (Gθ w E β) (Gv w E β) := by
  have h := hp w E β hw hE hb
  constructor
  · apply power_of_bounds hl
    obtain ⟨C,t,hC,ht,hh⟩ := hu.2 p (by unfold p; positivity)
    exact ⟨C,t,hC,ht,fun Λ x y hy => (h Λ hy.1 x y).1.trans (hh Λ x y hy)⟩
  · intro v hv
    obtain ⟨C,t,hC,ht,hh⟩ := hu.1 v hv
    exact ⟨C,t,hC,ht,fun Λ x y hy => (h Λ hy.1 x y).2 v hv |>.trans (hh Λ x y hy)⟩

lemma rows {w E h u s : ℝ} (hw : 0 < w) (hE : 0 < E) (hh : 0 < h)
    (hu : h < u) (hs : 2*u < s) (hm : PositiveMono (Gθ w E)) (hv : Volume)
    (solid : ∀ β, s < β → OnePoint w E β ∧
      ∀ δ, Valid δ → Solid (Bulk δ) (Gθ w E β) (Gv w E β))
    (hex : ∀ β, u < β → β < 2*u → ∀ δ, Valid δ →
      Hexatic (Bulk δ) (Gθ w E β) (Gv w E β))
    (liquid : ∀ β, 0 < β → β < h → ∀ δ, Valid δ →
      Liquid (Bulk δ) (Gθ w E β) (Gv w E β)) : PhaseDiagram := by
  have hd : Valid 1 := ⟨one_pos,le_rfl⟩
  refine ⟨w,E,h,u,s,hw,hE,hh,hu,by linarith,hs,?_,?_,?_,?_⟩
  · intro β hβ
    obtain ⟨μ,hg,hi,hb,hso,_,_⟩ := hv w E β hw hE (by linarith) 1 hd
    obtain ⟨ho,hf⟩ := solid β hβ
    exact ⟨hf,μ,hg,hi,hso (hf 1 hd),fun _ => hb ho⟩
  · intro β hβ hβ'
    obtain ⟨μ,hg,hi,_,_,hhe,_⟩ := hv w E β hw hE (by linarith) 1 hd
    have hf := hex β hβ hβ'
    exact ⟨hf,μ,hg,hi,hhe (hf 1 hd),by simp⟩
  · intro β hβ hβ'
    obtain ⟨μ,hg,hi,_,_,_,hli⟩ := hv w E β hw hE hβ 1 hd
    have hf := liquid β hβ hβ'
    exact ⟨hf,μ,hg,hi,hli (hf 1 hd),by simp⟩
  · intro δ hδ
    exact boundaries hh hu hs hm (fun β hb he => (liquid β hb he δ hδ).1)
      (fun β hb he => (hex β hb he δ hδ).1) (fun β hb => ((solid β hb).2 δ hδ).1)

theorem diagram (hu : U) (hl : L) (hh : H) (hv : Volume)
    (hm : FiniteComparison) (hp : Pinning) : PhaseDiagram := by
  obtain ⟨K,C,S,hK,hC,hS,low⟩ := hl
  obtain ⟨b₀,hb₀,up⟩ := hu (2*K) (by positivity)
  obtain ⟨ε,hε,hot⟩ := hh
  let u := b₀/3
  let w := K/u
  let E := C * (1 + log (2 + √(K/u))) / u
  have hU : 0 < u := by unfold u; positivity
  have hw : 0 < w := div_pos hK hU
  have he : 0 < E := by
    have : 0 ≤ log (2 + √(K/u)) := log_nonneg (by linarith [sqrt_nonneg (K/u)])
    unfold E; positivity
  let h := min (u/2) (ε/(1+E))
  let l := min 1 (min w E)
  let s := max (3*u) (S/l)
  have h₁ : 0 < h := by unfold h; positivity
  have h₂ : h < u := (min_le_left _ _).trans_lt (by linarith)
  have h₃ : 2*u < s := lt_of_lt_of_le (by linarith : 2*u < 3*u) (le_max_left _ _)
  refine rows hw he h₁ h₂ h₃ (hm.1 w E hw he).1 hv ?_ ?_ ?_
  · intro β hβ
    have hβ' : 0 < β := by linarith
    have hl' : 0 < l := by unfold l; positivity
    have hsl : S ≤ β*l := (div_le_iff₀ hl').mp ((le_max_right _ _).trans hβ.le)
    obtain ⟨ho,hs⟩ := (low w E β hw he hβ').2 hsl
    refine ⟨ho,fun δ hd => ⟨(hs δ hd).1,?_⟩⟩
    intro v hwv
    exact power_of_bounds ((hs δ hd).2 v hwv).1 ((hs δ hd).2 v hwv).2
  · intro β hβ hβ' δ hd
    have hβp := hU.trans hβ
    have huw : u*w = K := mul_div_cancel₀ _ hU.ne'
    have hkw : K ≤ β*w := huw.ge.trans (mul_le_mul_of_nonneg_right hβ.le hw.le)
    have hkw' : β*w ≤ 2*K := by
      rw [← huw,← mul_assoc]; exact mul_le_mul_of_nonneg_right hβ'.le hw.le
    have hD : C * (1 + log (2 + √(K/β))) ≤ β*E := by
      have hsqrt := sqrt_le_sqrt (div_le_div_of_nonneg_left hK.le hU hβ.le)
      have hlog := log_le_log (by positivity) (add_le_add_right hsqrt 2)
      apply le_trans _ (mul_le_mul_of_nonneg_right hβ.le he.le)
      unfold E
      rw [mul_div_cancel₀ _ hU.ne']
      exact mul_le_mul_of_nonneg_left (add_le_add_right hlog 1) hC.le
    have hz := up (β*w) (by positivity) hkw' β hβp (by unfold u at hβ'; linarith) δ hd
    rw [mul_div_cancel_left₀ _ hβp.ne'] at hz
    exact hexatic_of_pinning hw he hβp hp ((low w E β hw he hβp).1 hkw hD δ hd) hz
  · intro β hβ he'
    exact hot w E β hw he hβ ((lt_div_iff₀ (by positivity : 0 < 1+E)).mp
      (he'.trans_le (min_le_right _ _)))

theorem theorem1_of_blocks (hu : U) (hl : L) (hh : H) (hv : Volume)
    (hc : Comparisons) : Theorem1 := by
  have hk := fixedK_of_upper hu hc.2.2
  exact ⟨hc.1,diagram hu hl hh hv hc.1 hc.2.1,fixedCost_of_fixedK hk,hk⟩

theorem theorem1 (hu : U) (hl : L) (hh : H) (hv : Volume) : Theorem1 :=
  theorem1_of_blocks hu hl hh hv comparisons

end Melting

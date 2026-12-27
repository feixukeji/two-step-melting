import Melting.Upper.Marked
import Melting.Upper.Site

/-! Estimates for the decorated activities, uniformly over the real point
of the contour, the graph, and the integration variables. -/
noncomputable section
open Orientation Real MeasureTheory Finset Filter
namespace Melting.Upper

variable {E F D : Type} [Fintype E] [Fintype F] [Fintype D]

structure Marks (E F : Type) [Fintype E] [Fintype F] where
  c : F → E → ℝ
  row : ∀ f, ∑ e, |c f e| ≤ 3
  col : ∀ e, (univ.filter fun f => c f e ≠ 0).card ≤ 2
  card : Fintype.card E ≤ 3 * Fintype.card F

def Marks.Compatible (A : Marks E F) (w : E → CV) (b : (E → T) → F → T) (q : F → CV) :=
  ∀ (i : E → T) (f : F), liftR (vec (b i f)) - q f =
    ∑ e, (A.c f e:ℂ) • (liftR (vec (i e)) + w e)

variable {A : Marks E F} {w : E → CV} {b : (E → T) → F → T} {q : F → CV}

lemma Marks.Compatible.real (h : A.Compatible w b q) (i : E → T) (f : F) :
    ‖vec (b i f) - realPart (q f)‖ ≤ ∑ e, |A.c f e| * ‖vec (i e) + realPart (w e)‖ := by
  have he : vec (b i f) - realPart (q f) =
      ∑ e, A.c f e • (vec (i e) + realPart (w e)) := by
    have hh := congrArg realPart (h i f)
    simpa [realPart,liftR,Prod.ext_iff,Prod.fst_sum,Prod.snd_sum,Complex.re_sum] using hh
  rw [he]
  exact (norm_sum_le _ _).trans (by simp only [norm_smul,Real.norm_eq_abs]; exact le_rfl)

lemma Marks.Compatible.imag (h : A.Compatible w b q)
    (hw : ∀ e, ‖imaginary (w e)‖ ≤ 1) (f : F) : ‖imaginary (q f)‖ ≤ 3 := by
  have he : -imaginary (q f) = ∑ e, A.c f e • imaginary (w e) := by
    have hh := congrArg imaginary (h 0 f)
    simpa [imaginary,liftR,Prod.ext_iff,Prod.fst_sum,Prod.snd_sum,Complex.im_sum] using hh
  rw [← norm_neg,he]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (A.row f)
  apply sum_le_sum
  intro e _
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hw e)

/-- Conditions shared by all activities at the chosen smoothing time
and block size. -/
structure Parameters (K t C : ℝ) (n : ℕ) : Prop where
  ht : 0 < t
  hc : 0 < C
  hn : 0 < n
  row : 48*t*tiltCost K ≤ n
  width_ok : 2/(n:ℝ) ≤ width K
  edge : ∀ w : CV, ‖imaginary w‖ ≤ 1 → ‖deltaEdge t w‖ ≤ activity
  face : 10*C/n * edgeConst t ^ 3 ≤ activity^3
  local_limit : ∀ κ : ℝ, ∀ (hk : 1 ≤ κ) (hu : κ ≤ K), LL hk hu n C

theorem parameters (K : ℝ) :
    ∃ t C : ℝ, ∃ L : ℕ, 0 < L ∧ Parameters K t C (L^2) := by
  obtain ⟨t,ht,he⟩ := choose_heat activity activity_pos
  obtain ⟨C,hC,N,hll⟩ := tilted_local_limit K 3 (by norm_num)
  have hw := width_pos K
  have ha := activity_pos
  let S := max (N:ℝ) (max (48*t*tiltCost K)
    (max (2/width K) (10*C*edgeConst t^3/activity^3)))
  obtain ⟨L,hL⟩ := exists_nat_gt (max 1 S)
  have h1 := (max_lt_iff.mp hL).1
  have hp : 0 < L := by exact_mod_cast (show (0:ℝ) < L by linarith)
  have hs : S ≤ ((L^2:ℕ):ℝ) :=
    (max_lt_iff.mp hL).2.le.trans (by push_cast; nlinarith)
  obtain ⟨hN,hR⟩ := max_le_iff.mp hs
  obtain ⟨hr,hR⟩ := max_le_iff.mp hR
  obtain ⟨hd,hf⟩ := max_le_iff.mp hR
  refine ⟨t,C,L,hp,⟨by linarith,hC,by positivity,hr,?_,he t le_rfl,?_,?_⟩⟩
  · rwa [div_le_iff₀ (by positivity),mul_comm,← div_le_iff₀ hw]
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (activity^3)]
    exact (div_le_iff₀ (by positivity)).mp hf
  · exact fun κ hk hu => (hll _ (by exact_mod_cast hN) κ hk hu).1

variable {κ K t C : ℝ} {n : ℕ}

def localWeight (hk : 1 ≤ κ) (hu : κ ≤ K) (n : ℕ) (t : ℝ)
    (w : E → CV) (b : (E → T) → F → T) (q : F → CV) (v : D → CV) :=
  (∫ i, covered hk hu n t w b q i ∂Measure.count) * ∏ j, deltaEdge t (v j)

theorem Parameters.local_bound (H : Parameters K t C n) (hk : 1 ≤ κ) (hu : κ ≤ K)
    (h : A.Compatible w b q) (hw : ∀ e, ‖imaginary (w e)‖ ≤ 1)
    {v : D → CV} (hv : ∀ j, ‖imaginary (v j)‖ ≤ 1) :
    ‖localWeight hk hu n t w b q v‖ ≤
      (activity^3)^Fintype.card F * activity^Fintype.card D := by
  have he := covered_estimate hk hu H.ht H.hc (H.local_limit κ hk hu) H.face
    A.c A.row A.col A.card w hw b q (h.imag hw) h.real
  rw [localWeight,norm_mul,norm_prod]
  have ha := activity_pos
  apply mul_le_mul he.2 _ (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  simpa only [prod_const,card_univ] using prod_le_prod₀
    (s := univ) (fun _ _ => norm_nonneg _) (fun j _ => H.edge (v j) (hv j))

end Melting.Upper

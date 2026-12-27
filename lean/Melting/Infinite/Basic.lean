import Melting.Blocks
import Melting.Coordinates
import Orientation.Infinite.Tight
import Orientation.Rotation

noncomputable section
open Orientation MeasureTheory Filter Real Topology
namespace Melting.Infinite
open Orientation.Infinite (cont_B cont_fill center_mem)

instance : BorelSpace Config := Prod.borelSpace (α := State) (β := Edge → ℤ)

lemma rect (x : T) (n : ℕ) : IsBox (box x n) := by
  refine ⟨⟨_,center_mem x n⟩,x.1-↑(2*n),x.1+↑(2*n),x.2-↑(2*n),x.2+↑(2*n),?_⟩
  intro i j; simp [box]; omega

lemma ng_add (m n : T → ℤ) (z : Config) :
    gaugeN m (gaugeN n z) = gaugeN (m+n) z := by
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · funext e; simp only [gaugeN,Pi.add_apply,add_smul]; abel
  · funext e; simp only [gaugeN,Pi.add_apply]; abel

lemma ng_zero (z : Config) : gaugeN 0 z = z := by simp [gaugeN]

lemma ng_energy (Λ : Region) (w E : ℝ) (n : T → ℤ) (z : Config) :
    energy Λ w E (gaugeN n z) = energy Λ w E z := by
  unfold energy
  rw [(real_gaugeN n z).1,(real_gaugeN n z).2,lift_action]

def Stable (F : Config → ℝ) := ∀ n z, F (gaugeN n z) = F z

lemma canonical_ng (n : T → ℤ) (z : Config) :
    canonical (gaugeN n z) = canonical z := by
  rw [canonical,ng_add,canonical]
  congr 1
  funext x
  rw [Pi.add_apply,Ω_gaugeN,add_div,mul_div_cancel_left₀ _ (show √3 ≠ 0 by positivity),
    Int.floor_add_intCast]
  omega

lemma canonical_angle (z : Config) (x : T) :
    Ω (canonical z) x / √3 ∈ Set.Ico (0:ℝ) 1 := by
  rw [canonical,Ω_gaugeN,add_div,mul_div_cancel_left₀ _ (show √3 ≠ 0 by positivity),
    Int.cast_neg,← sub_eq_add_neg]
  exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩

lemma cont_s (e : Edge) : Continuous (fun z : Config => (z.2 e : ℝ)) :=
  (continuous_of_discreteTopology (f := fun i : ℤ => (i : ℝ))).comp
    ((continuous_apply e).comp continuous_snd)

lemma cont_Ω (x : T) : Continuous (fun z => Ω z x) := by
  apply Continuous.div_const
  apply continuous_finsetSum
  intro e _
  have hb : Continuous (fun z : Config => B z.1 e) := (cont_B e).comp continuous_fst
  have hs := cont_s e
  unfold endpoint dot
  split <;> fun_prop

lemma cont_ng : Continuous (fun y : (T → ℤ) × Config => gaugeN y.1 y.2) := by
  refine (continuous_snd.fst.fst.prodMk (continuous_pi fun e => ?_)).prodMk
    (continuous_pi fun e => ?_)
  · exact ((continuous_apply e).comp continuous_snd.fst.snd).sub
      ((continuous_of_discreteTopology (f := fun k : ℤ => k • R (head e - tail e))).comp
        ((continuous_apply _).comp continuous_fst))
  · fun_prop

lemma meas_canonical : Measurable canonical := by
  have h : Measurable (fun z : Config => fun x => -⌊Ω z x / √3⌋) :=
    Measurable.of_eval fun x => ((cont_Ω x).measurable.div_const _).floor.neg
  exact cont_ng.measurable.comp (h.prodMk measurable_id)

/-- A continuous section for the integer angle gauge in the lifted product. -/
def anchor (z : Config) := gaugeN (fun x => -(z.1.2 (x,0)).1) z

lemma anchor_ng (n : T → ℤ) (z : Config) : anchor (gaugeN n z) = anchor z := by
  rw [anchor,ng_add,anchor]
  congr 1
  funext x
  simp [gaugeN,tail,head,R,a]

lemma cont_anchor : Continuous anchor := by
  exact cont_ng.comp ((continuous_pi (fun x => ((continuous_apply (x,0)).comp
    (continuous_fst (X := State) (Y := Edge → ℤ)).snd).fst.neg)).prodMk continuous_id)

lemma cont_draw (Λ : Region) : Continuous (fun y : Config × Draw Λ => draw Λ y.1 y.2) := by
  refine ((cont_fill Λ).comp (continuous_fst.fst.prodMk
    (continuous_snd.fst.fst.prodMk continuous_snd.snd))).prodMk (continuous_pi fun e => ?_)
  split <;> fun_prop

lemma cont_E (Λ : Region) (w E : ℝ) : Continuous (energy Λ w E) := by
  have hb (e) : Continuous (fun z : Config => B z.1 e) := (cont_B e).comp continuous_fst
  have hc (f) : Continuous (fun z : Config => curl (fun e => (z.2 e : ℝ)) f) := by
    have := cont_s
    unfold curl; split <;> fun_prop
  have hq (f) : Continuous (fun z : Config => localQ (B z.1) (fun e => z.2 e) f) := by
    have := cont_s
    simp_rw [localQ_center]; unfold curl; split <;> fun_prop
  unfold energy action P Orientation.sq dot
  refine Continuous.add (Continuous.add ?_ (continuous_const.mul ?_)) (continuous_const.mul ?_)
  · apply Continuous.div_const; apply continuous_finsetSum; intro i _
    exact ((continuous_const.mul (hb i).fst).add (continuous_const.mul (hb i).snd)).pow 2
  · apply continuous_finsetSum; intro i _
    exact ((hq i).fst.mul (hq i).fst).add ((hq i).snd.mul (hq i).snd)
  · exact continuous_finsetSum _ fun i _ => (hc i).pow 2

lemma cont_ρ (Λ : Region) (w E β : ℝ) :
    Continuous (fun y : Config × Draw Λ => ρ Λ w E β y.1 y.2) :=
  (continuous_const.mul ((cont_E Λ w E).comp (cont_draw Λ))).rexp

lemma ref_cell (Λ : Region) : ∀ᵐ t ∂ref Λ, t.2 ∈ cell Λ :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (cell_measurable Λ))

lemma draw_draw (Λ : Region) (z : Config) (t v : Draw Λ) :
    draw Λ (draw Λ z t) v = draw Λ z v := by
  refine Prod.ext (Orientation.Infinite.fill_fill Λ _ _ _) ?_
  funext e; simp only [draw]; split <;> simp_all

end Melting.Infinite

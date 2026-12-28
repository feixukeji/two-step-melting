import Melting.Fine.Identification

/-! Matrix convergence along any path with a limiting unit direction. -/
noncomputable section
open Orientation Filter
open scoped Topology
namespace Melting.Fine

variable {w β : ℝ}

theorem Formula.remainder (h : Formula w β) :
    Tendsto (fun k => bulkSpectrum w β k - longitudinal w β (chi w β) k)
      (𝓝[≠] (0:V)) (𝓝 (0:Mat)) := by
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h.2.1 i j

lemma coord_cont (i : Axis) : Continuous (fun z => coord z i) := by
  unfold coord
  by_cases he : i = 0
  · simp [he]; exact continuous_fst
  · simp [he]; exact continuous_snd

theorem Formula.along (h : Formula w β) {ι : Type} {l : Filter ι}
    {k : ι → V} {e : V} (hk : Tendsto k l (𝓝[≠] 0))
    (he : Tendsto (fun n => direction (k n)) l (𝓝 e)) (hu : Orientation.sq e = 1) :
    Tendsto (fun n => bulkSpectrum w β (k n)) l (𝓝 (longitudinal w β (chi w β) e)) := by
  have hd : direction e = e := by simp [direction,length,hu]
  have hc (i : Axis) : Tendsto (fun n => (coord (direction (k n)) i : ℂ)) l
      (𝓝 (coord e i : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (((coord_cont i).tendsto _).comp he)
  have hm : Tendsto (fun n => longitudinal w β (chi w β) (k n)) l
      (𝓝 (longitudinal w β (chi w β) e)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simp only [longitudinal_eq,hd]
    exact ((hc i).const_mul _).mul (hc j)
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using (h.remainder.comp hk).add hm

end Melting.Fine

import Melting.Lower.Coordinates
import Melting.Finite

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

open MeasureTheory
variable {Λ : Region} {w E β : ℝ}

def z (x : Draw Λ) := draw Λ 0 x

lemma gaugeB (m : SiteShift Λ) (x : Draw Λ) : B (z (drawGauge Λ m + x)).1 = B (z x).1 :=
  funext (gauge_B m (x.1.1,x.2))

lemma gaugeS (m : SiteShift Λ) (x : Draw Λ) : (z (drawGauge Λ m + x)).2 = (z x).2 := by
  funext e
  simp [z,drawGauge,draw,embedSample]

/-- The same quadratic law as for pinning supplies all window widths. -/
def spread (hΛ : IsBox Λ) (hw : 0 < w) (hE : 0 < E) :
    Window.Data (ref Λ) (drawGauge Λ).range :=
  ⟨(encoding Λ).cost (fullRows Λ w E),fun _ => sq_nonneg _,ref_law _,
    fun _ ht => (encoding Λ).law _ (full_int hΛ hw hE ht)⟩

variable [d₀ : Regime] {H : Face → V} {k : Face → ℝ}
lemma gaugeCharge (m : SiteShift Λ) (x : Draw Λ) :
    charge (z (drawGauge Λ m + x)) = charge (z x) := by
  have hs (e) : (z (drawGauge Λ m + x)).1.2 e =
      zeroExtend m (head e) - zeroExtend m (tail e) + (z x).1.2 e :=
    gauge_slip m (x.1.1,x.2) e
  have hb (f : Face) : burgers (z (drawGauge Λ m + x)) f = burgers (z x) f := by
    obtain ⟨x',b⟩ := f
    simp only [burgers,curl,hs,gaugeS]
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
      simp only [head,tail,Fin.reduceEq,↓reduceIte,add_right_comm x' a Orientation.b] <;> abel
  funext f
  simp only [charge,c,hb,gaugeS]

lemma obs_gauge (m : SiteShift Λ) (x : Draw Λ) (β K : ℝ) (s : Slot Λ → ℝ) :
    observable Λ β K s H k (z (drawGauge Λ m + x)) = observable Λ β K s H k (z x) := by
  have hq (f : Face) :
      lat (Q (z (drawGauge Λ m + x)) f) = lat (Q (z x) f) := by
    rw [← localQ_eq,gaugeB,gaugeS,localQ_eq]
  simp only [observable,gaugeCharge,rows,gaugeB,hq]

lemma obs_meas (β K : ℝ) (s : Slot Λ → ℝ) :
    Measurable (fun x : Draw Λ => observable Λ β K s H k (z x)) := by
  apply measurable_from_prod_countable_right
  intro m
  apply Continuous.measurable
  have hr (i : Slot Λ) : Continuous (fun v : Disp Λ => rows Λ β K (z (m,v)) i) := by
    rcases i with i|i|i
    · have h : Continuous fun v : Disp Λ => B (z (m,v)).1 i := continuous_B Λ 0 m.1 i
      exact continuous_const.mul ((continuous_const.mul h.fst).add (continuous_const.mul h.snd))
    · exact continuous_const (y := rows Λ β K (z (m,0)) (.inr (.inl i)))
    · exact continuous_const (y := rows Λ β K (z (m,0)) (.inr (.inr i)))
  exact (continuous_const (y := probe (faces Λ) (field H k) (charge (z (m,0))))).add
    (continuous_finsetSum _ fun i _ => continuous_const.mul (hr i))

variable {n : ℕ} {t M : ℝ}
structure Cold (n : ℕ) (t w E β : ℝ) : Prop where
  large : 8 ≤ t
  spacing : wide n
  positive : 0 < β
  slip : 0 < w
  defect : 0 < E
  base : target t ≤ β * unitScale^2
  stiffness : target t ≤ β*w
  vector : d₀.scalar = false → coreMin t n d₀.shift ≤ β*w
  scalar : coreMin t n d₀.shift ≤ β*E

/-- Characteristic function bound on the original double section. In the scalar
regime only c is expanded, while the full Q term is included in the Gaussian rows. -/
theorem cf (hΛ : IsBox Λ) (h : Cold n t w E β) (s : Slot Λ → ℝ)
    (A : Modular H k M) :
    exp (-(chargeCost t * M + ∑ e, s e^2)) ≤
      expect Λ w E β (fun y => cos (observable Λ β (β*w) s H k y)) := by
  let r := chargeCost t * M + ∑ e, s e^2
  let F := observable Λ β (β*w) s H k
  let W := ρ Λ w E β 0
  have hm : Measurable W := measurable_ρ _ _ _ _ _
  have hi : Integrable W (ref Λ) := integrable_ρ hΛ h.slip h.defect h.positive
  have hf : Measurable (fun x : Draw Λ => cos (F (z x))) := (obs_meas _ _ _).cos
  have hi' : Integrable (fun x => W x * cos (F (z x))) (ref Λ) := by
    apply hi.norm.mono' (hm.mul hf).aestronglyMeasurable
    filter_upwards with x
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)
  have hip : Integrable (fun x => W x * (cos (F (z x)) - exp (-r))) (ref Λ) := by
    simp_rw [mul_sub]
    exact hi'.sub (hi.mul_const _)
  have ho (a b : Draw Λ) : F (z (a-b)) = F (z a) - F (z b) := by
    unfold z F; rw [draw_sub,obs_sub]
  have hW : W = gauss (rawQ Λ w E β) := (gauss_full h.slip h.defect β).symm
  have hh : 0 ≤ ∫ x, W x * (cos (F (z x)) - exp (-r)) ∂ref Λ := by
    apply Window.positive_integral (f := fun x => W x * (cos (F (z x)) - exp (-r)))
      (spread hΛ h.slip h.defect) (hm.mul (hf.sub measurable_const)) hip
    · rintro _ ⟨m,rfl⟩ x
      have hw : W (drawGauge Λ m + x) = W x := by
        rw [hW,gauss,gauss]
        exact congrArg (fun a : ℝ => exp (-a))
          (((encoding Λ).law (fullRows Λ w E) (t := β)
            (full_int hΛ h.slip h.defect h.positive)).gauge _ ⟨m,rfl⟩ x)
      rw [hw,show F (z (drawGauge Λ m + x)) = F (z x) from obs_gauge m x _ _ _]
    · intro x
      have hw : W (-x) = W x := by
        rw [hW]; simp [gauss,rawQ,Encoding.cost]
      have ho' := ho 0 0
      rw [sub_self,sub_self] at ho'
      have hneg := ho 0 x
      rw [zero_sub,ho',zero_sub] at hneg
      rw [hw,hneg,cos_neg]
    · intro N x
      have hu : coreMin t n d₀.shift ≤ (if d₀.scalar then β*E else β*w) := by
        split
        · exact h.scalar
        · exact h.vector (Bool.eq_false_iff.mpr ‹_›)
      have hs := (kernel h.large h.spacing h.positive h.base h.stiffness hu h.scalar s A
        (fun i => z (x i)) (fun _ => draw_active _)).test
      have he (a b : Draw Λ) : W (a-b) =
          exp (-(∑ i, (rows Λ β (β*w) (z a) i - rows Λ β (β*w) (z b) i)^2) / 2) *
          ∏ f ∈ faces Λ, exp (-penalty (if d₀.scalar then β*E else β*w) (β*E) f
            (charge (z a) f - charge (z b) f)) := by
        unfold W ρ z
        rw [draw_sub,factor h.positive h.slip]
        simp only [rows_sub,charge_sub,Pi.sub_apply]
      simp only [ho,he]
      exact hs
  simp_rw [mul_sub] at hh
  rw [integral_sub hi' (hi.mul_const _),integral_mul_const,sub_nonneg,mul_comm] at hh
  exact (le_div_iff₀ (massAt_pos hΛ h.slip h.defect h.positive)).mpr hh
end Melting.Lower

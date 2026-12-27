import Melting.Infinite.Average

noncomputable section
open Orientation MeasureTheory Filter Topology Real
namespace Melting.Infinite
open Orientation.Infinite (D bulk_clear bulk_subset)

variable {δ w E β : ℝ} {μ : Measure Config} {l : Filter ℕ} [l.NeBot]

/-- Any pointwise interval that holds for all eligible boxes passes to the same state. -/
def Inherits (δ : ℝ) (F G : Corr) : Prop :=
  ∀ Λ x y, AllPairs Λ x y → ∀ b : ℝ,
    ((∀ Δ, Bulk δ Δ x y → b ≤ F Δ x y) → b ≤ G Λ x y) ∧
    ((∀ Δ, Bulk δ Δ x y → F Δ x y ≤ b) → G Λ x y ≤ b)

lemma Inherits.ordered {F G : Corr} (h : Inherits δ F G) (ho : Ordered (Bulk δ) F) :
    Ordered AllPairs G :=
  fun Λ x y hxy => (h Λ x y hxy _).1 (fun Δ => ho Δ x y)

lemma Inherits.power {F G : Corr} (h : Inherits δ F G) (hp : Power (Bulk δ) F) :
    Power AllPairs G := by
  obtain ⟨c,C,u,v,hc,hC,hu,hv,H⟩ := hp
  exact ⟨c,C,u,v,hc,hC,hu,hv,fun Λ x y hxy =>
    ⟨(h Λ x y hxy _).1 (fun Δ hd => (H Δ x y hd).1),
     (h Λ x y hxy _).2 (fun Δ hd => (H Δ x y hd).2)⟩⟩

lemma Inherits.expUpper {F G : Corr} (h : Inherits δ F G) (hp : ExpUpper (Bulk δ) F) :
    ExpUpper AllPairs G := by
  obtain ⟨C,u,hC,hu,H⟩ := hp
  exact ⟨C,u,hC,hu,fun Λ x y hxy => (h Λ x y hxy _).2 (fun Δ => H Δ x y)⟩

omit [l.NeBot] in
lemma lim_stable (H : WeakLimit (avg w E β) μ l)
    {g : Config → ℝ} (hs : Stable g) (hg : Continuous g) (hR : ∀ z, |g z| ≤ 1) :
    Tendsto (fun n => ∫ z, g z ∂avg w E β n) l (𝓝 (∫ z, g z ∂μ.map canonical)) := by
  rw [integral_map meas_canonical.aemeasurable hg.measurable.aestronglyMeasurable]
  simp_rw [show ∀ z, g (canonical z) = g z from fun z => hs _ z]
  exact H _ hg _ hR

lemma inherits (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) (hl : l ≤ atTop)
    (H : WeakLimit (avg w E β) μ l) (f : T → T → Config → ℝ)
    (hs : ∀ x y, Stable (f x y)) (hg : ∀ x y, Continuous (f x y))
    (hR : ∀ x y z, |f x y z| ≤ 1) :
    Inherits δ (fun Λ x y => expect Λ w E β (f x y))
      (fun _ x y => ∫ z, f x y z ∂μ.map canonical) := by
  intro Λ x y hxy b
  have ht := lim_stable H (hs x y) (hg x y) (hR x y)
  have he : ∀ᶠ n in l, ∀ r ∈ D n, Bulk δ (box r (2*n)) x y := by
    filter_upwards [(bulk_clear x (δ * radius x y)).filter_mono hl,
      (bulk_clear y (δ * radius x y)).filter_mono hl] with n hx hy
    exact fun r hr => ⟨rect _ _,hxy,hx r hr,hy r hr⟩
  constructor
  · intro h
    apply ge_of_tendsto ht
    filter_upwards [he] with n hn
    apply avg_lower hw hE hb n (hg x y).measurable (hR x y)
    rw [stable_comp (hs x y)]
    exact fun r hr => h _ (hn r hr)
  · intro h
    apply le_of_tendsto ht
    filter_upwards [he] with n hn
    apply avg_upper hw hE hb n (hg x y).measurable (hR x y)
    rw [stable_comp (hs x y)]
    exact fun r hr => h _ (hn r hr)

lemma angular_limit (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) (hl : l ≤ atTop)
    (H : WeakLimit (avg w E β) μ l) :
    Inherits δ (Gθ w E β) (Ainf (μ.map canonical)) :=
  inherits hw hE hb hl H theta (fun x y n z => theta_gaugeN n z x y)
    (fun x y => Real.continuous_cos.comp (continuous_const.mul ((cont_Ω x).sub (cont_Ω y))))
    (fun _ _ _ => abs_cos_le_one _)

lemma position_limit (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) (hl : l ≤ atTop)
    (H : WeakLimit (avg w E β) μ l) (v : V) :
    Inherits δ (Gv w E β v) (Xinf (μ.map canonical) v) :=
  inherits hw hE hb hl H (pos v) (fun _ _ _ _ => rfl)
    (fun _ _ => by unfold pos position dot u cart; fun_prop) (fun _ _ _ => abs_cos_le_one _)

lemma cont_single (x) : Continuous (single x) :=
  Real.continuous_cos.comp (continuous_const.mul (cont_Ω x))

lemma one_limit (hw : 0 < w) (hE : 0 < E) (hb : 0 < β) (hl : l ≤ atTop)
    (H : WeakLimit (avg w E β) μ l) (ho : OnePoint w E β) :
    1/2 ≤ ∫ z, single 0 z ∂μ.map canonical := by
  have hs : Stable (single 0) := fun n z => single_gaugeN n z 0
  have hR : ∀ z, |single 0 z| ≤ 1 := fun _ => abs_cos_le_one _
  apply ge_of_tendsto (lim_stable H hs (cont_single 0) hR)
  filter_upwards [(bulk_subset {0}).filter_mono hl] with n hn
  apply avg_lower hw hE hb n (cont_single 0).measurable hR
  rw [stable_comp hs]
  exact fun r hr => ho _ (rect _ _) 0 (hn r hr (Finset.mem_singleton_self _))

lemma angle_rotate (t : ℝ) (z : Config) (x : T) :
    Ω (rotate t z.1,z.2) x = Ω z x + t := by
  have he (e : Edge) : endpoint (B (rotate t z.1)) (fun i => z.2 i) e x =
      endpoint (B z.1) (fun i => z.2 i) e x + t := by
    rw [endpoint,B_rotate,endpoint]
    have h := dir_unit e
    unfold Orientation.sq dot at h
    simp only [dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linarith only [congrArg (fun u => t*u) h]
  simp only [Ω,angle,he,Finset.sum_add_distrib,Finset.sum_const,star_size,nsmul_eq_mul]
  push_cast
  ring

lemma broken_of_single (h : 0 < ∫ z, single 0 z ∂μ) : Broken μ := by
  let t := √3/2
  have he (z) : single 0 (rotation t z) = -single 0 z := by
    rw [rotation,canonical,single_gaugeN,single,angle_rotate,
      show p*(Ω z 0 + t) = p*Ω z 0 + π by
        rw [mul_add]; unfold t p; field_simp,cos_add_pi]
    rfl
  have hm : Measurable (rotation t) := meas_canonical.comp
    (((measurable_rotate t).comp measurable_fst).prodMk measurable_snd)
  refine ⟨t,fun hfix => ?_⟩
  have hi := integral_map (hm.aemeasurable (μ := μ)) (cont_single 0).measurable.aestronglyMeasurable
  simp_rw [he] at hi
  rw [hfix,integral_neg] at hi
  linarith

end Melting.Infinite

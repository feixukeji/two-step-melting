import Melting.Upper.CoarseCurl

/-! Exact integrand factorization and uniform small face corrections for
the coarse triangular lattice, on every permitted analytic line. -/
noncomputable section
open Orientation Real Filter
namespace Melting.Upper

variable {κ K : ℝ} {n : ℕ} {Λ : Region} {s : Set ℂ}

def bare (Λ : Region) (κ t : ℝ) (n : ℕ) (Y : ↥(edges Λ) → CV) (p : Sample Λ) :=
  heat t (sampleField Λ p - Y) *
    (∏ f ∈ faces Λ, (W κ n (q (fill Λ 0 p) f):ℂ))

lemma bare_eq (Λ : Region) (κ t : ℝ) (n : ℕ) (Y : ↥(edges Λ) → CV) (p : Sample Λ) :
    bare Λ κ t n Y p = heat t (sampleField Λ p - Y) *
      ∏ f, (W κ n (sampleCurl Λ p f):ℂ) := by
  rw [bare,product_faces]
  where
    product_faces :
        (∏ f ∈ faces Λ, (W κ n (q (fill Λ 0 p) f):ℂ)) = ∏ f, (W κ n (sampleCurl Λ p f):ℂ) := by
      simp_rw [sampleCurl,W_neg]
      exact Finset.prod_subtype (faces Λ) (fun _ => Iff.rfl) _

lemma scalar_holo {E F : Type} [Fintype E] [Fintype F]
    (hk : 1 ≤ κ) (hu : κ ≤ K) (c : F → E → ℝ) (t : ℝ) (hs : IsOpen s)
    (Q : ℂ → F → CV) (hq : DifferentiableOn ℂ Q s) (hi : ∀ z ∈ s, InTube n K (Q z)) :
    DifferentiableOn ℂ (fun z => scalarFactor hk hu n t c (Q z)) s := by
  have hd (i : F) : DifferentiableOn ℂ
      (fun z => globalChart hk hu (average n (Q z i))) s := by
    have h := differentiableOn_pi.mp hq i
    exact globalChart_holo hk hu hs (f := fun z => average n (Q z i))
      (by unfold average; fun_prop) fun z hz => (hi z hz i).trans_lt
        (by unfold width; linarith [chart_pos K])
  have ht := tiltArray_holo hk hu hs hq hi
  have hj (e : E) := differentiableOn_pi.mp
    ((adjoint c).differentiable.comp_differentiableOn ht) e
  have hv (i : F) := differentiableOn_pi.mp hq i
  have ha (i : F) : DifferentiableOn ℂ (fun z => amplitude hk hu n (Q z i)) s :=
    (hd i).snd.snd
  have hl (i : F) : DifferentiableOn ℂ (fun z => legendre hk hu n (Q z i)) s := by
    unfold legendre logMoment tilt bil
    fun_prop
  have hg (e : E) : DifferentiableOn ℂ
      (fun z => gram (adjoint c (tiltArray hk hu n (Q z)) e)
        (adjoint c (tiltArray hk hu n (Q z)) e)) s := by
    have h := hj e
    simp only [Function.comp_def] at h
    unfold gram bil
    fun_prop
  unfold scalarFactor
  dsimp only
  apply DifferentiableOn.mul
  · apply DifferentiableOn.fun_finsetProd
    exact fun i _ => (ha i).div_const _
  · apply DifferentiableOn.cexp
    exact (DifferentiableOn.fun_sum (fun i _ => (hl i).neg)).sub
      (DifferentiableOn.mul (differentiableOn_const _) (DifferentiableOn.fun_sum (fun e _ => hg e)))

/-- The lower bound on n is independent of the lattice, base point,
and complex parameter domain. The constant kernel normalization is
the same on both sides of the identity. -/
theorem simultaneous_factor (K t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ κ : ℝ, ∀ (hk : 1 ≤ κ) (hu : κ ≤ K),
    ∀ (Λ : Region) (s : Set ℂ), IsOpen s →
    ∀ (Y : ℂ → ↥(edges Λ) → CV), DifferentiableOn ℂ Y s →
    ∀ a : ↥(faces Λ) → V, (∀ z ∈ s, ‖incidence (coeff Λ) (Y z) - liftArray a‖ ≤ 1) →
    ∃ (Q : ℂ → ↥(faces Λ) → CV) (X : ℂ → ↥(edges Λ) → CV),
      DifferentiableOn ℂ Q s ∧ DifferentiableOn ℂ X s ∧
      DifferentiableOn ℂ (fun z => scalarFactor hk hu n t (coeff Λ) (Q z)) s ∧
      (∀ f b, DifferentiableOn ℂ (fun z => globalError hk hu n b (Q z f)) s) ∧
      ∀ z ∈ s, incidence (coeff Λ) (X z) = Q z ∧
        X z = Y z - (t:ℂ) • adjoint (coeff Λ) (tiltArray hk hu n (Q z)) ∧
        (∀ f, ‖imaginary (Q z f)‖ ≤ 2 ∧ ∀ b, ‖globalError hk hu n b (Q z f)‖ ≤
          C/n * (1+‖vec b - realPart (Q z f)‖^2)) ∧
        ∀ p : Sample Λ, bare Λ κ t n (Y z) p =
          scalarFactor hk hu n t (coeff Λ) (Q z) * (heat t (sampleField Λ p - X z) *
            ∏ f, (1 + globalError hk hu n (sampleCurl Λ p f) (Q z f))) := by
  obtain ⟨C,hC,N,hll⟩ := tilted_local_limit K 2 (by norm_num)
  refine ⟨C,hC,?_⟩
  apply eventually_atTop.1
  have hw := (tendsto_const_div_atTop_nhds_zero_nat 2).eventually_lt_const (width_pos K)
  have ht' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (48*t*tiltCost K))
  filter_upwards [eventually_ge_atTop N,hw,ht',eventually_gt_atTop (0:ℕ)] with
    n hn hw hn' np κ hk hu Λ s hs Y hY a ha
  let c := coeff Λ
  let b := fun z => incidence c (Y z) - liftArray a
  have hb : DifferentiableOn ℂ b s :=
    ((incidence c).differentiable.comp_differentiableOn hY).sub (differentiableOn_const _)
  have H := coarse_small Λ K ht np hw.le hn'
  obtain ⟨q₀,Q,hq,_,he⟩ := H.simultaneous hk hu a hs b hb ha
  have hi (z) (hz : z ∈ s) := (he z hz).2.2
  have hm (f : ↥(faces Λ)) (z) (hz : z ∈ s) : ‖imaginary (Q z f)‖ ≤ 2 := by
    apply (imaginary_le _ (q₀ f)).trans
    apply (norm_le_pi_norm (Q z-liftArray q₀) f).trans
    have hh := (he z hz).2.1
    have hb' : ‖b z‖ ≤ 1 := ha z hz
    linarith
  let X := fun z => Y z - (t:ℂ) • adjoint c (tiltArray hk hu n (Q z))
  have hx : DifferentiableOn ℂ X s := by
    have h := (adjoint c).differentiable.comp_differentiableOn (tiltArray_holo hk hu hs hq hi)
    exact hY.sub (h.const_smul (t:ℂ))
  obtain ⟨hl,hd⟩ := hll n hn κ hk hu
  refine ⟨Q,X,hq,hx,scalar_holo hk hu c t hs Q hq hi,
    fun f b => hd s hs _ (differentiableOn_pi.mp hq f) (hm f) b,?_⟩
  intro z hz
  have hf : Q z = incidence c (Y z) - faceMatrix t c (tiltArray hk hu n (Q z)) := by
    simpa only [b,add_sub_cancel] using (he z hz).1
  have hc : incidence c (X z) = Q z := recentered_curl hk hu t c (Y z) (Q z) hf
  refine ⟨hc,rfl,fun f => ⟨hm f z hz,fun j => hl j _ (hm f z hz)⟩,?_⟩
  intro p
  rw [bare_eq]
  exact factor hk hu np ht c _ _ _ _ _ (hi z hz) hc (sample_incidence Λ p) rfl

end Melting.Upper

import Melting.Fine.Scalar.LongWave

/-! The independent bond covariance has a fixed stencil. Symmetry
prevents a boundary row from seeing the deep interior. -/
noncomputable section
open Orientation Real Filter Finset
open scoped RealInnerProductSpace Classical
namespace Melting.Fine.Scalar
variable {n m d : ℕ} {B : ℝ} {F G H : Family} {w β r : ℝ}

lemma RegularField.congr (h : RegularField G) (he : Near F G) : RegularField F :=
  RegularField.closure fun ε hp => ⟨_,h,he ε hp⟩

lemma simple_zero : Simple 0 := by
  refine ⟨0,0,le_rfl,.of_forall fun _ => ⟨le_rfl,?_,?_⟩⟩
  · intro ω i; simp
  · intros; rfl

lemma Near.zero_of_sub (h : Near (F-G) 0) : Near F G := by
  simpa using h.add (Near.refl G)

lemma Near.sub_zero (h : Near F G) : Near (F-G) 0 := by simpa using h.sub (Near.refl G)

lemma Deep.around {x y : ↥(pad n)} (h : Deep (d+d) x)
    (hy : Melting.Upper.grid x y ≤ d) : Deep d y := h.step hy

lemma restrict_error (d : ℕ) (hn : 2*d ≤ n) (X : Field n m) (hb : 0 ≤ B)
    (h : ∀ ω, Uniform B (X ω)) :
    rms (X - restrictDeep d ∘ X) ≤ border n d*B := by
  rw [← zero_add (border _ _ * _),← mul_zero (6:ℝ)]
  apply rms_strip le_rfl hb hn
  · intro ω i hi
    rw [Pi.sub_apply,Function.comp_apply,PiLp.sub_apply,restrict_in hi,sub_self,abs_zero]
  intro ω i hi
  rw [Pi.sub_apply,Function.comp_apply,PiLp.sub_apply,restrict_out hi,sub_zero]
  exact h _ _

lemma stencil.boundary {D : Output n →ₗ[ℝ] Output n} (hd : stencil d D)
    (hs : ∀ u v, ⟪u,D v⟫ = ⟪v,D u⟫)
    (v : Output n) (i : Index n) (hi : ¬ Deep d i.1) :
    D (restrictDeep (d+d) v) i = 0 := by
  rw [← unit_inner,real_inner_comm,hs,PiLp.inner_apply]
  apply sum_eq_zero
  intro j _
  by_cases hj : Deep (d+d) j.1
  · have he : cut (neighbors n d j.1) (unit n i) = 0 := by
      ext k
      have hn : i ∉ neighbors n d j.1 := fun h => hi (hj.around (mem_filter.mp h).2)
      by_cases hk : k = i <;> simp [cut,unit_entry,hk,hn]
    rw [hd.cut_eq j (hj.mono (Nat.le_add_right _ _)),he,map_zero,PiLp.zero_apply,inner_zero_right]
  rw [restrict_out hj,inner_zero_left]

lemma stencil.rim_cost {D : Output n →ₗ[ℝ] Output n} (hd : stencil d D)
    (hs : ∀ u v, ⟪u,D v⟫ = ⟪v,D u⟫) (hc : ∀ u, ‖D u‖ ≤ ‖u‖)
    (v : Output n) :
    ‖D v - restrictDeep d (D v)‖ ≤ ‖v - restrictDeep (d+d) v‖ := by
  apply le_trans _ (hc _)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [map_sub,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  apply sum_le_sum
  intro i _
  rw [PiLp.sub_apply,PiLp.sub_apply]
  by_cases hi : Deep d i.1
  · rw [restrict_in hi,sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  rw [restrict_out hi,hd.boundary hs _ _ hi]

namespace Parameters
variable (p : Parameters w β r)

lemma local_contraction (u : Output n) : ‖(p.A n).localCov u‖ ≤ ‖u‖ := by
  have ht := (p.A n).root_le ( (p.A n).root u)
  rw [Frame.root_squared] at ht
  have hi := pow_le_pow_left₀ (norm_nonneg _) ht 2
  rw [← real_inner_self_eq_norm_sq ((p.A n).root u),Frame.root_inner] at hi
  have he : (p.A n).localCov u = (p.A n).proj u - (p.A n).T u := by
    rw [Frame.T,LinearMap.sub_apply,sub_sub_cancel]
  have hh : ⟪(p.A n).proj u,(p.A n).T u⟫ = ⟪u,(p.A n).T u⟫ := by
    obtain ⟨v,hv⟩ := (p.A n).image_T u
    rw [← hv,Frame.proj_orth]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [he,norm_sub_sq_real,hh]
  linarith only [hi,pow_le_pow_left₀ (norm_nonneg _) (p.norm_proj u) 2,(p.A n).nn u]

def insideCov (F : Family) : Family := fun s => restrictDeep 5 ∘ (p.A s.2.1).localCov ∘ F s

lemma reference_near (hb : 0 ≤ B) (hf : ∀ᶠ s in bulk, ∀ ω, Uniform B (F s ω)) :
    Near (act p.referenceOp F) (p.insideCov F) := by
  intro ε he
  filter_upwards [hf,eventually_border (5+5) B he] with s hs ht
  apply le_trans _ ((restrict_error _ ht.1 _ hb hs).trans ht.2)
  apply le_trans _ (one_mul _).le
  apply rms_mono zero_le_one
  intro ω
  rw [one_mul]
  exact (p.cov_stencil _).rim_cost (p.A _).local_symm p.local_contraction _

lemma ref_regular (hf : Simple F) : RegularField (act p.referenceOp F) := by
  obtain ⟨d,B,hb,h⟩ := hf
  apply RegularField.congr _ (p.reference_near hb (h.mono fun _ h => h.bound))
  apply Simple.regular
  refine ⟨5+d,2*(√(volumeBound 5)*B),by positivity,?_⟩
  filter_upwards [h] with s hs
  exact hs.transform (p.cov_stencil _).restricted (by positivity) fun ω =>
    stencil.uniform (δ := 0) p.local_contraction (p.cov_stencil _)
      (fun _ _ _ => by rw [sub_self,norm_zero]) zero_le_one _ hb (hs.bound ω)

lemma ref_comm (hf : Simple F) {a} (ha : Slow a) :
    Near (comm p.referenceOp a F) 0 := by
  obtain ⟨d,B,hb,h⟩ := hf
  have he : ∀ᶠ s in bulk, ∀ ω, Uniform B (act (wave a) F s ω) := by
    filter_upwards [h] with s hs
    intro ω i
    change |a s i.1 * F s ω i| ≤ B
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha.bound s _)).trans (hs.bound _ _)
  have ht := stencil.comm (fun n => p.cov_stencil n)
    (fun _ _ _ => row_norm p.local_contraction _) zero_le_one hb (h.mono fun _ h => h.bound) ha
  apply Near.sub_zero
  exact (p.reference_near hb he).trans
    (ht.trans ((p.reference_near hb (h.mono fun _ h => h.bound)).symm.act ha.contract))

end Parameters
end Melting.Fine.Scalar

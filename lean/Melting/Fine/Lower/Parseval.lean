import Melting.Fine.Lower.Fields
import Melting.ElasticRows

/-! Parseval with the original elastic normalization, counting both
orientations of triangle exactly once. -/
noncomputable section
open Orientation Orientation.Infinite Real MeasureTheory Finset
namespace Melting.Fine.Lower

variable {Λ : Region} {X : Edge → V} {w β : ℝ}

lemma sum_normal (h : Supported Λ X) :
    (∑ x ∈ sites Λ, normal X 0 x ^ 2) + (∑ x ∈ sites Λ, normal X 1 x ^ 2) +
      (∑ x ∈ sites Λ, normal X 2 x ^ 2) = ∑ e ∈ edges Λ, P X e ^ 2 := by
  have hs : edges Λ ⊆ sites Λ ×ˢ (univ : Finset (Fin 3)) :=
    fun _ he => mem_product.mpr ⟨mem_sites he,mem_univ _⟩
  rw [sum_subset hs (fun e _ he => by simp [P,h e he,dot]),sum_product]
  simp only [Fin.sum_univ_three,sum_add_distrib,normal]

lemma sum_face (h : Supported Λ X) :
    ((∑ x ∈ sites Λ, face X true Prod.fst x ^ 2) +
      (∑ x ∈ sites Λ, face X true Prod.snd x ^ 2)) +
    ((∑ x ∈ sites Λ, face X false Prod.fst x ^ 2) +
      (∑ x ∈ sites Λ, face X false Prod.snd x ^ 2)) =
    ∑ f ∈ faces Λ, Orientation.sq (curl X f) := by
  have hs : faces Λ ⊆ sites Λ ×ˢ (univ : Finset Bool) :=
    fun _ he => mem_product.mpr ⟨mem_sites_face he,mem_univ _⟩
  rw [sum_subset hs (fun f _ hf => by rw [inactive_curl X h f hf,sq_zero]),sum_product]
  simp only [Fintype.sum_bool,Orientation.sq,dot,face,pow_two,sum_add_distrib]
  ring

lemma elastic_parseval (h : Supported Λ X) :
    IntegrableOn (fun k => (freq Λ X k).elastic) bz ∧
    (∫ k in bz, (freq Λ X k).elastic) = mass * ∑ e ∈ edges Λ, P X e ^ 2 := by
  have hi (i) := hat_sq_int (sites Λ) (normal X i)
  simp_rw [Mode.elastic,p_hat,q_hat,s_hat]
  refine ⟨((hi 0).fun_add (hi 1)).fun_add (hi 2),?_⟩
  rw [integral_add ((hi 0).fun_add (hi 1)) (hi 2),integral_add (hi 0) (hi 1),
    parseval (h.normal 0),parseval (h.normal 1),parseval (h.normal 2),
    ← mul_add,← mul_add,sum_normal h]

lemma curl_parseval (h : Supported Λ X) :
    IntegrableOn (fun k => (freq Λ X k).curls k) bz ∧
    (∫ k in bz, (freq Λ X k).curls k) = mass * ∑ f ∈ faces Λ, Orientation.sq (curl X f) := by
  have hx (i) := hat_sq_int (sites Λ) (face X i Prod.fst)
  have hy (i) := hat_sq_int (sites Λ) (face X i Prod.snd)
  have hi (i) := (hx i).fun_add (hy i)
  simp_rw [Mode.curls,fun k => (up_hat Λ X k).1,fun k => (up_hat Λ X k).2,
    fun k => (down_hat h k).1,fun k => (down_hat h k).2]
  refine ⟨(hi true).fun_add (hi false),?_⟩
  rw [integral_add (hi true) (hi false),integral_add (hx true) (hy true),
    integral_add (hx false) (hy false)]
  simp_rw [parseval (h.face _ (l := Prod.fst) rfl),parseval (h.face _ (l := Prod.snd) rfl),
    ← mul_add,sum_face h]

theorem energy_parseval (h : Supported Λ X) (hw : 0 < w) (hb : 0 < β) :
    IntegrableOn (fun k => (freq Λ X k).energy k w) bz ∧
    (∫ k in bz, (freq Λ X k).energy k w) =
      mass / β * ‖elasticRows Λ w β X‖^2 := by
  obtain ⟨hi,he⟩ := elastic_parseval h
  obtain ⟨hj,hc⟩ := curl_parseval h
  refine ⟨(hi.div_const _).fun_add (hj.const_mul _),?_⟩
  unfold Mode.energy
  rw [integral_add (hi.div_const _) (hj.const_mul _),integral_div,integral_const_mul,
    he,hc,elastic_norm Λ hw hb]
  field_simp

end Melting.Fine.Lower

import Melting.Upper.Fibers

/-! Finite real data: coarse bonds in physical coordinates, plus all
but one charge of each coarse face. The last charge enforces the curl. -/
noncomputable section
open Orientation Real MeasureTheory Finset
namespace Melting.Upper.Block

abbrev Extra (Λ : Region) (n : ℕ) := ↥(faces Λ) → Fin n → T
abbrev Points (Λ : Region) (n : ℕ) := Sample Λ × Extra Λ n
abbrev Data (Λ : Region) (n : ℕ) := BondArray Λ × (↥(faces Λ) → Fin n → V)
abbrev refD (Λ : Region) (n : ℕ) := Restrict.product Λ (Extra Λ n)
abbrev subgroup (Λ : Region) (n : ℕ) := (Restrict.pad Λ (Extra Λ n)).range

def bondsAt (Λ : Region) : Sample Λ →+ BondArray Λ :=
  (AddMonoidHom.fst _ _).comp (encoding₀ Λ).val

lemma bondsAt_apply (Λ : Region) (p : Sample Λ) (i : ↥(edges Λ)) :
    bondsAt Λ p i = sampleB p i := rfl

def coordinates (Λ : Region) (n : ℕ) : Points Λ n →+ Data Λ n where
  toFun z := (bondsAt Λ z.1, fun f i => lat (z.2 f i))
  map_zero' := by simp; rfl
  map_add' _ _ := by simp; rfl

lemma readable (Λ : Region) (n : ℕ) : Readable (subgroup Λ n) (coordinates Λ n) := by
  have h : Measurable (coordinates Λ n) := by
    have hB : Measurable (bondsAt Λ) :=
      Measurable.of_eval fun i => (cont_sampleB Λ i).measurable
    have hq : Measurable (fun p : Extra Λ n => fun f i => lat (p f i)) :=
      measurable_of_countable _
    exact (hB.comp measurable_fst).prodMk (hq.comp measurable_snd)
  refine ⟨?_,fun l => l.continuous_of_finiteDimensional.measurable.comp h⟩
  rintro _ ⟨m,rfl⟩
  have he : bondsAt Λ (gauge Λ m) = 0 := by
    exact congrArg Prod.fst ((encoding₀ Λ).vanishes _ ⟨m,rfl⟩)
  simp [coordinates,Restrict.pad,he]; rfl

def extendB (Λ : Region) : BondArray Λ →ₗ[ℝ] (Edge → V) :=
  (fieldB Λ).comp (LinearMap.inl ℝ _ _)

variable {Λ : Region} {n : ℕ}

lemma extendB_apply (X : BondArray Λ) (e : Edge) :
    extendB Λ X e = if h : e ∈ edges Λ then X ⟨e,h⟩ else 0 := rfl

lemma extendB_bonds (p : Sample Λ) : extendB Λ (bondsAt Λ p) = sampleB p := by
  funext e
  by_cases he : e ∈ edges Λ
  · simp [extendB_apply,he,bondsAt_apply]
  · simp [extendB_apply,he,sampleB,inactive_B _ e he]

def curlRow (Λ : Region) (f : Face) : BondArray Λ →ₗ[ℝ] V where
  toFun x := curl (extendB Λ x) f
  map_add' x y := by rw [map_add]; simp only [curl,Pi.add_apply]; split <;> abel
  map_smul' c x := by
    rw [map_smul]
    simp only [curl,Pi.smul_apply,RingHom.id_apply]; split <;> simp [smul_add,smul_sub]

def elasticSq (Λ : Region) : QuadraticForm ℝ (BondArray Λ) :=
  ∑ e ∈ edges Λ, QuadraticMap.linMulLin ((longitudinal Λ e)) (longitudinal Λ e)
where
  longitudinal (Λ : Region) (e : Edge) : BondArray Λ →ₗ[ℝ] ℝ :=
    { toFun X := P (extendB Λ X) e
      map_add' := by intro x y; simp [P,dot]; ring
      map_smul' := by intro c x; simp [P,dot]; ring }

def vSq : QuadraticForm ℝ V :=
  QuadraticMap.linMulLin (LinearMap.fst ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ) +
  QuadraticMap.linMulLin (LinearMap.snd ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ)

def curlSq (Λ : Region) : QuadraticForm ℝ (BondArray Λ) :=
  ∑ f ∈ faces Λ, vSq.comp (curlRow Λ f)

def extraEntry (Λ : Region) (n : ℕ) (f : ↥(faces Λ)) (j : Fin n) : Data Λ n →ₗ[ℝ] V where
  toFun x := x.2 f j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def subcharge (Λ : Region) (n : ℕ) (f : ↥(faces Λ)) (i : Fin (n+1)) : Data Λ n →ₗ[ℝ] V :=
  Fin.cons (α := fun _ => Data Λ n →ₗ[ℝ] V)
    ((curlRow Λ f).comp (LinearMap.fst ℝ _ _) - ∑ j, extraEntry Λ n f j)
    (extraEntry Λ n f) i

def chargeCost (Λ : Region) (n : ℕ) : QuadraticForm ℝ (Data Λ n) :=
  ∑ f, ∑ j, vSq.comp (subcharge Λ n f j)

def original (Λ : Region) (K β : ℝ) :=
  (β/2) • elasticSq Λ + K • curlSq Λ
def raised (Λ : Region) (n : ℕ) (K γ : ℝ) :=
  (γ/2) • ((elasticSq Λ + curlSq Λ).comp (LinearMap.fst ℝ _ (↥(faces Λ) → Fin n → V))) +
    (1+K) • chargeCost Λ n

lemma vSq_eval (x : V) : vSq x = Orientation.sq x := by simp [vSq,Orientation.sq,dot]
lemma elastic_eval (X : BondArray Λ) :
    elasticSq Λ X = ∑ e ∈ edges Λ, P (extendB Λ X) e ^ 2 := by
  simp [elasticSq,elasticSq.longitudinal,pow_two]
lemma curl_eval (X : BondArray Λ) :
    curlSq Λ X = ∑ f ∈ faces Λ, Orientation.sq (curl (extendB Λ X) f) := by
  simp [curlSq,curlRow,vSq_eval]
lemma combined (X : BondArray Λ) : elasticSq Λ X + curlSq Λ X = quad Λ (extendB Λ X) := by
  rw [elastic_eval,curl_eval]; rfl

lemma subcharge_sum (X : Data Λ n) (f : ↥(faces Λ)) :
    ∑ i, subcharge Λ n f i X = curl (extendB Λ X.1) f := by
  simp [Fin.sum_univ_succ,subcharge,curlRow,extraEntry,LinearMap.sum_apply]

lemma charge_eval (X : Data Λ n) :
    chargeCost Λ n X = ∑ f, ∑ j, Orientation.sq (subcharge Λ n f j X) := by
  simp [chargeCost,vSq_eval]

lemma raised_eval (X : Data Λ n) (K γ : ℝ) :
    raised Λ n K γ X = γ/2 * quad Λ (extendB Λ X.1) + (1+K)*chargeCost Λ n X := by
  simp [raised,combined]

lemma original_eval (X : BondArray Λ) (K β : ℝ) :
    original Λ K β X = β/2 * elasticSq Λ X + K*curlSq Λ X := by simp [original]

lemma lat_sum {I : Type} [Fintype I] (x : I → T) : lat (∑ i, x i) = ∑ i, lat (x i) := by
  let l : T →+ V := ⟨⟨lat,lat_zero⟩,lat_add⟩
  exact map_sum l x _

def totalCharge (p : Sample Λ) (f : Face) := -q (fill Λ 0 p) f

lemma totalCharge_eq (p : Sample Λ) (f : Face) :
    lat (totalCharge p f) = curl (sampleB p) f := by
  rw [sampleB,curl_B,totalCharge]
  simpa using lat_sub 0 (q (fill Λ 0 p) f)

lemma subcharge_eval (p : Points Λ n) (f : ↥(faces Λ)) :
    ∑ i, Orientation.sq (subcharge Λ n f i (coordinates Λ n p)) =
      faceCost (totalCharge p.1 f) (p.2 f) := by
  simp [Fin.sum_univ_succ,subcharge,curlRow,extraEntry,LinearMap.sum_apply,coordinates,
    extendB_bonds,faceCost,lat_sub,lat_sum,totalCharge_eq]

lemma raised_sample (p : Points Λ n) (K γ : ℝ) :
    raised Λ n K γ (coordinates Λ n p) =
      γ/2 * Gaussian.cost (Gaussian.field p.1) +
        (1+K) * ∑ f : ↥(faces Λ), faceCost (totalCharge p.1 f) (p.2 f) := by
  rw [raised_eval,charge_eval]
  simp_rw [subcharge_eval]
  rw [Gaussian.cost,Gaussian.field_eq]
  change γ/2 * quad Λ (extendB Λ (bondsAt Λ p.1)) + _ = _
  rw [extendB_bonds]

end Melting.Upper.Block

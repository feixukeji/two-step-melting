import Orientation.Normalization

/-! Integrability of local tests. The bounds here are allowed to depend on the test. -/
noncomputable section
open MeasureTheory Real
namespace Orientation

variable {Λ : Region} {w₀ β : ℝ} {w : Core}

/-- Linear growth on the integration cell and measurability on the full product. -/
structure Controlled (Λ : Region) (g : State → ℝ) : Prop where
  meas : Measurable (fun p => g (fill Λ 0 p))
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ p : Sample Λ, p.2 ∈ cell Λ →
    |g (fill Λ 0 p)| ≤ K * (1 + ‖p.1‖)

namespace Controlled
variable {g h : State → ℝ}

lemma add (hg : Controlled Λ g) (hh : Controlled Λ h) : Controlled Λ (fun s => g s + h s) := by
  obtain ⟨K,hK,hg'⟩ := hg.bound
  obtain ⟨L,hL,hh'⟩ := hh.bound
  refine ⟨hg.meas.add hh.meas,K+L,add_nonneg hK hL,fun p hp => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hg' p hp) (hh' p hp))

lemma scale (hg : Controlled Λ g) (r : ℝ) : Controlled Λ (fun s => r * g s) := by
  obtain ⟨K,hK,hg'⟩ := hg.bound
  refine ⟨measurable_const.mul hg.meas,|r| * K,by positivity,fun p hp => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg' p hp) (abs_nonneg _)

lemma sub (hg : Controlled Λ g) (hh : Controlled Λ h) : Controlled Λ (fun s => g s - h s) := by
  simpa [sub_eq_add_neg] using hg.add (hh.scale (-1))

lemma sum {ι : Type} (D : Finset ι) (f : ι → State → ℝ) (hf : ∀ i, Controlled Λ (f i)) :
    Controlled Λ (fun s => ∑ i ∈ D, f i s) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨measurable_const,0,le_rfl,by simp⟩
  | @insert i D hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

lemma dotTest {X : State → V} (v : V)
    (h₁ : Controlled Λ (fun s => (X s).1)) (h₂ : Controlled Λ (fun s => (X s).2)) :
    Controlled Λ (fun s => dot v (X s)) := (h₁.scale v.1).add (h₂.scale v.2)

lemma chargeCoord (e : Edge) (i : Axis) :
    Controlled Λ (fun s => if i = 0 then ((s.2 e).1 : ℝ) else ((s.2 e).2 : ℝ)) := by
  constructor
  · apply measurable_from_prod_countable_right
    intro m
    simp only [fill]
    exact measurable_const
  refine ⟨1,zero_le_one,fun p _ => ?_⟩
  by_cases he : e ∈ edges Λ
  · have hi := norm_le_pi_norm p.1 ⟨e,he⟩
    rw [Prod.norm_def,Int.norm_eq_abs,Int.norm_eq_abs,max_le_iff] at hi
    simp only [fill,he,↓reduceDIte,one_mul]
    split <;> linarith [hi.1,hi.2]
  · simp [fill,he]
    positivity

lemma vertexCoord (x : T) (i : Axis) :
    Controlled Λ (fun s => coord (s.1 x) i) := by
  constructor
  · simp only [coord,fill]
    split_ifs <;> fun_prop
  refine ⟨1,zero_le_one,fun p hp => ?_⟩
  by_cases hx : x ∈ Λ
  · obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := hp ⟨x,hx⟩
    simp only [fill,hx,↓reduceDIte,coord,one_mul]
    split
    · rw [abs_of_nonneg h₁]; linarith [norm_nonneg p.1]
    · rw [abs_of_nonneg h₃]; linarith [norm_nonneg p.1]
  · simp [fill,hx,coord]
    positivity

lemma dotCart {X : State → V} (v : V)
    (h₁ : Controlled Λ (fun s => (X s).1)) (h₂ : Controlled Λ (fun s => (X s).2)) :
    Controlled Λ (fun s => dot v (cart (X s))) := by
  apply dotTest (X := fun s => cart (X s))
  · simpa [cart,div_eq_mul_inv,mul_comm] using h₁.add (h₂.scale 2⁻¹)
  · simpa [cart,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using
      (h₂.scale (√3)).scale 2⁻¹

lemma dotB (e : Edge) (v : V) : Controlled Λ (fun s => dot v (B s e)) := by
  have hu (x : T) : Controlled Λ (fun s => dot v (u s x)) := by
    exact dotCart (X := fun s => s.1 x) v (vertexCoord x 0) (vertexCoord x 1)
  have hm : Controlled Λ (fun s => dot v (lat (s.2 e))) := by
    exact dotCart (X := fun s => ((s.2 e).1,(s.2 e).2)) v (chargeCoord e 0) (chargeCoord e 1)
  have hd (x y : V) : dot v (x-y) = dot v x - dot v y := by simp [dot]; ring
  simp only [B,d,hd]
  exact ((hu (head e)).sub (hu (tail e))).sub hm

lemma dotQ (f : Face) (v : V) : Controlled Λ (fun s => dot v (lat (q s f))) := by
  have hd (x y : V) : dot v (x-y) = dot v x - dot v y := by simp [dot]; ring
  have ha (x y : V) : dot v (x+y) = dot v x + dot v y := by simp [dot]; ring
  have h (s : State) : lat (q s f) = -curl (B s) f := by simp [curl_B]
  have hn (x : V) : dot v (-x) = (-1) * dot v x := by simp [dot]; ring
  simp only [h,hn,curl]
  split <;> simp only [hd,ha]
  · exact (((dotB _ v).add (dotB _ v)).sub (dotB _ v)).scale _
  · exact (((dotB _ v).sub (dotB _ v)).sub (dotB _ v)).scale _

lemma edge (D : Finset Edge) (G : Edge → V) : Controlled Λ (edgeTest D G) :=
  sum D (fun e s => dot (G e) (B s e)) fun e => dotB e _
lemma face (D : Finset Face) (h : Face → V) : Controlled Λ (faceTest D h) :=
  sum D (fun f s => dot (h f) (lat (q s f))) fun f => dotQ f _
lemma rotation (x : T) : Controlled Λ (omega x) := by
  change Controlled Λ (fun s => omega x s)
  simpa [omega,edgeTest,div_eq_mul_inv,mul_comm] using
    (edge (Λ := Λ) (starEdges x) (fun e => J (dir e))).scale 6⁻¹

theorem moment (hg : Controlled Λ g) (hw : admissibleCore w₀ w) (hb : 0 < β)
    (F : Strain) (t : ℝ) (n : ℕ) :
    Integrable (fun p : Sample Λ => density Λ w β F t 0 p * g (fill Λ 0 p)^n) (reference Λ) := by
  obtain ⟨K,hK,hg'⟩ := hg.bound
  refine ((polynomial_moment Λ F t 0 hw hb n).const_mul (K^n)).mono'
    (((measurable_density Λ F t 0 w β).mul (hg.meas.pow_const n)).aestronglyMeasurable) ?_
  filter_upwards [ae_cell Λ] with p hp
  have hd := density_nonneg Λ F t 0 w β p
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hd]
  calc
    _ ≤ density Λ w β F t 0 p * (K * (1 + ‖p.1‖))^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hg' p hp) n) hd
    _ = _ := by rw [mul_pow]; ring

lemma cosine (hg : Controlled Λ g) (hw : admissibleCore w₀ w) (hb : 0 < β) (r : ℝ) :
    Integrable (fun p : Sample Λ =>
      density Λ w β 0 0 0 p * cos (r * g (fill Λ 0 p))) (reference Λ) := by
  refine (integrable_density Λ 0 0 0 hw hb).mono'
    (((measurable_density Λ 0 0 0 w β).mul
    ((hg.scale r).meas.cos)).aestronglyMeasurable) (Filter.Eventually.of_forall fun p => ?_)
  have hd := density_nonneg Λ 0 0 0 w β p
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hd]
  exact mul_le_of_le_one_right hd (abs_cos_le_one _)

end Controlled

theorem observable_moments (hw : admissibleCore w₀ w) (hb : 0 < β) (Λ : Region)
    (D : Finset Edge) (G : Edge → V) (A : Finset Face) (h : Face → V) (x y : T)
    (F : Strain) (t : ℝ) (n : ℕ) :
    let M := fun g : State → ℝ =>
      Integrable (fun p => density Λ w β F t 0 p * g (fill Λ 0 p)^n) (reference Λ)
    M (edgeTest D G) ∧ M (faceTest A h) ∧ M (omega x) ∧ M (fun s => omega x s - omega y s) :=
  ⟨(Controlled.edge _ _).moment hw hb F t n, (Controlled.face _ _).moment hw hb F t n,
   (Controlled.rotation _).moment hw hb F t n,
   ((Controlled.rotation _).sub (Controlled.rotation _)).moment hw hb F t n⟩

end Orientation

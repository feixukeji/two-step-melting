import Melting.Fine.Scalar.Boundary

/-! Finite-range fields on independent histories, stationary away from
the boundary. Locality refers to the entire time history of a site. -/
noncomputable section
open Orientation Real Finset Filter
open Melting.Upper (grid_symm grid_triangle grid_self square mem_square)
open scoped RealInnerProductSpace Classical
namespace Melting.Fine.Scalar
local notation "ρ" => Melting.Upper.grid
variable {n m d l : ℕ} {x y : ↥(pad n)} {ω η : Path n m} {X Y : Field n m} {B C : ℝ}

def Same (d : ℕ) (x y : ↥(pad n)) (ω η : Path n m) :=
  ∀ z z' : ↥(pad n), ρ x z ≤ d → z'.val = z.val+(y.val-x.val) →
    ∀ i j, ω j (z,i) = η j (z',i)

lemma Same.mono (h : Same d x y ω η) (hl : l ≤ d) : Same l x y ω η :=
  fun z z' hz => h z z' (hz.trans hl)

lemma Same.step (h : Same (d+l) x y ω η) {z z' : ↥(pad n)} (hz : ρ x z ≤ d)
    (he : z'.val = z.val+(y.val-x.val)) : Same l z z' ω η := by
  intro u v hu hv
  rw [he,add_sub_cancel_left] at hv
  exact h u v ((grid_triangle _ z _).trans (Nat.add_le_add hz hu)) hv

lemma Same.permutation (m : ℕ) (hx : Deep d x) (hy : Deep d y) :
    ∃ p : Equiv.Perm (Path n m), ∀ ω, Same d x y ω (p ω) := by
  obtain ⟨p,hp⟩ := translate_perm (t := y.val-x.val) (show square x d ⊆ pad n from
    hx.trans (domain_pad _)) (fun z hz => domain_pad _ (hy.site (by
      rw [step_grid]; exact mem_square.mp hz)))
  let P : Equiv.Perm (Path n m) :=
    { toFun ω j i := ω j (p.symm i.1,i.2)
      invFun ω j i := ω j (p i.1,i.2)
      left_inv := by intro ω; funext j i; simp
      right_inv := by intro ω; funext j i; simp }
  refine ⟨P,fun ω z z' hz he i j => ?_⟩
  have ht : z' = p z := Subtype.ext (he.trans (hp z (mem_square.mpr hz)).symm)
  simp [P,ht]

structure Cylinder (d : ℕ) (B : ℝ) (X : Field n m) : Prop where
  nn : 0 ≤ B
  bound : ∀ ω, Uniform B (X ω)
  equal : ∀ x y, Deep d x → Deep d y → ∀ ω η, Same d x y ω η →
    ∀ i, X ω (x,i) = X η (y,i)

lemma avg_coord (X : Field n m) (i : Index n) : avg X i = avg (fun ω => X ω i) :=
  avg_map (EuclideanSpace.proj i).toLinearMap _
lemma pred_coord (X : Field n m) (ω) (i : Index n) :
    predict X ω i = predict (fun η => X η i) ω :=
  predict_map (EuclideanSpace.proj i).toLinearMap _ _

namespace Cylinder

lemma mono (h : Cylinder d B X) (hl : d ≤ l) (hc : B ≤ C) : Cylinder l C X :=
  ⟨h.nn.trans hc,fun ω i => (h.bound ω i).trans hc,fun _ _ hx hy _ _ he =>
    h.equal _ _ (hx.mono hl) (hy.mono hl) _ _ (he.mono hl)⟩
lemma add (h : Cylinder d B X) (g : Cylinder l C Y) : Cylinder (d+l) (B+C) (X+Y) := by
  refine ⟨add_nonneg h.nn g.nn,fun ω i => (abs_add_le _ _).trans
    (add_le_add (h.bound ω i) (g.bound ω i)),?_⟩
  intro x y hx hy ω η he i
  simp only [Pi.add_apply,PiLp.add_apply,(h.mono (Nat.le_add_right d l) le_rfl).equal
    _ _ hx hy _ _ he i,(g.mono (Nat.le_add_left l d) le_rfl).equal _ _ hx hy _ _ he i]
lemma scale (h : Cylinder d B X) (a : ℝ) : Cylinder d (|a| * B) (a • X) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nn,?_,?_⟩
  · intro ω i
    rw [Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (h.bound ω i) (abs_nonneg _)
  · intro x y hx hy ω η he i
    rw [Pi.smul_apply,Pi.smul_apply,PiLp.smul_apply,PiLp.smul_apply,h.equal _ _ hx hy _ _ he i]
lemma sub (h : Cylinder d B X) (g : Cylinder l C Y) : Cylinder (d+l) (B+C) (X-Y) := by
  simpa [sub_eq_add_neg] using h.add (g.scale (-1))

lemma mean (h : Cylinder d B X) (hx : Deep d x) (hy : Deep d y) (i : Channel) :
    avg X (x,i) = avg X (y,i) := by
  obtain ⟨p,hp⟩ := Same.permutation m hx hy
  rw [avg_coord,avg_coord,← avg_equiv p (fun ω => X ω (y,i))]
  exact congrArg avg (funext fun ω => h.equal _ _ hx hy _ _ (hp ω) i)

lemma prediction (h : Cylinder d B X) : Cylinder d B (predict X) := by
  refine ⟨h.nn,fun ω i => ?_,?_⟩
  · rw [pred_coord]
    exact abs_avg_le fun _ => abs_avg_le fun _ => h.bound _ _
  intro x y hx hy ω η he i
  obtain ⟨p,hp⟩ := Same.permutation m hx hy
  rw [pred_coord,pred_coord]
  apply congrArg avg
  funext j
  rw [past,past,← avg_equiv p (fun z => X (join j η z) (y,i))]
  apply congrArg avg
  funext a
  refine h.equal _ _ hx hy _ _ ?_ i
  intro z z' hz hz' k b
  simp only [join]; split
  · exact he z z' hz hz' k b
  · exact hp a z z' hz hz' k b

lemma agree (h : Cylinder d B X) (hx : Deep (l+d) x) (hy : Deep (l+d) y)
    (he : Same (l+d) x y ω η) : Agree l x y (X ω) (X η) := by
  intro z hz i
  have hz' : ρ y (z+(y.val-x.val)) ≤ l := by rwa [step_grid]
  let a : ↥(pad n) := ⟨z,domain_pad _ ((hx.mono (Nat.le_add_right _ _)).site hz)⟩
  let b : ↥(pad n) := ⟨_,domain_pad _ ((hy.mono (Nat.le_add_right _ _)).site hz')⟩
  rw [filled _ a,filled _ b]
  exact h.equal a b (hx.step hz) (hy.step hz') _ _ (he.step hz rfl) i

lemma transform (h : Cylinder d B X) {F : Output n → Output n} (hf : stencil l F)
    (hc : 0 ≤ C) (hu : ∀ ω, Uniform C (F (X ω))) : Cylinder (l+d) C (F ∘ X) :=
  ⟨hc,hu,fun x y hx hy _ _ he => hf x y (hx.mono (Nat.le_add_right _ _))
    (hy.mono (Nat.le_add_right _ _)) _ _ (h.agree hx hy he)⟩

end Cylinder

def Simple (F : Family) := ∃ d B, 0 ≤ B ∧ ∀ᶠ s in bulk, Cylinder d B (F s)
def RegularField (F : Family) := ∀ ε : ℝ, 0 < ε → ∃ G : Family,
  Simple G ∧ ∀ᶠ s in bulk, rms (F s-G s) ≤ ε

variable {F G : Family}
lemma Simple.bounded (h : Simple F) : Bounded F := by
  obtain ⟨d,B,hb,hB⟩ := h
  exact ⟨6*B,by positivity,hB.mono fun _ hs => rms_uniform hb hs.bound⟩
lemma Simple.regular (h : Simple F) : RegularField F := fun _ he =>
  ⟨F,h,(Near.refl F) _ he⟩
lemma Simple.add (h : Simple F) (g : Simple G) : Simple (F+G) := by
  obtain ⟨d,B,hb,hB⟩ := h
  obtain ⟨l,C,hc,hC⟩ := g
  exact ⟨d+l,B+C,add_nonneg hb hc,(hB.and hC).mono fun _ h => h.1.add h.2⟩
lemma Simple.scale (h : Simple F) (a : ℝ) : Simple (a • F) := by
  obtain ⟨d,B,hb,hB⟩ := h
  exact ⟨d,|a| * B,by positivity,hB.mono fun _ h => h.scale a⟩

namespace RegularField
lemma bounded (h : RegularField F) : Bounded F := by
  obtain ⟨G,hG,he⟩ := h _ one_pos
  obtain ⟨C,hc,hC⟩ := hG.bounded
  refine ⟨1+C,by positivity,?_⟩
  filter_upwards [he,hC] with s hs ht
  exact (sub_add_cancel (F s) (G s) ▸ rms_add (F s-G s) (G s)).trans (add_le_add hs ht)

lemma closure (h : ∀ ε : ℝ, 0 < ε → ∃ G : Family,
    RegularField G ∧ ∀ᶠ s in bulk, rms (F s-G s) ≤ ε) : RegularField F := by
  intro ε he
  obtain ⟨G,hG,h₁⟩ := h _ (half_pos he)
  obtain ⟨H,hH,h₂⟩ := hG _ (half_pos he)
  refine ⟨H,hH,?_⟩
  filter_upwards [h₁,h₂] with s hs ht
  exact (rms_triangle _ (G s) _).trans (by linarith)

lemma add (h : RegularField F) (g : RegularField G) : RegularField (F+G) := by
  intro ε he
  obtain ⟨X,hX,h₁⟩ := h _ (half_pos he)
  obtain ⟨Y,hY,h₂⟩ := g _ (half_pos he)
  refine ⟨X+Y,hX.add hY,?_⟩
  filter_upwards [h₁,h₂] with s hs ht
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm]
  exact (rms_add _ _).trans (by linarith)

lemma scale (h : RegularField F) (a : ℝ) : RegularField (a • F) := by
  intro ε he
  obtain ⟨X,hX,h₁⟩ := h _ (div_pos he (show 0 < |a|+1 by positivity))
  refine ⟨a • X,hX.scale a,?_⟩
  filter_upwards [h₁] with s hs
  rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,rms_smul]
  rw [le_div_iff₀ (by positivity)] at hs
  linarith [rms_nn (F s-X s)]
lemma sub (h : RegularField F) (g : RegularField G) : RegularField (F-G) := by
  simpa [sub_eq_add_neg] using h.add (g.scale (-1))

lemma prediction (h : RegularField F) : RegularField (fun s => predict (F s)) := by
  intro ε he
  obtain ⟨X,⟨d,B,hb,hB⟩,h₁⟩ := h ε he
  refine ⟨fun s => predict (X s),⟨d,B,hb,hB.mono fun _ h => h.prediction⟩,?_⟩
  filter_upwards [h₁] with s hs
  exact (congrArg rms (predict_sub (F s) (X s))).symm.trans_le ((rms_pred _).trans hs)
end RegularField
end Melting.Fine.Scalar

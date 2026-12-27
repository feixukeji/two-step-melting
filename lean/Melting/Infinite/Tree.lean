import Melting.Infinite.Basic

noncomputable section
open Orientation MeasureTheory
namespace Melting.Infinite
open Orientation.Infinite (edge_sub)

variable {Λ Δ : Region}

def takeD (Λ : Region) : Config →+ Draw Λ where
  toFun z := ((fun e => z.1.2 e, fun e => z.2 e),fun x => z.1.1 x)
  map_zero' := rfl
  map_add' _ _ := rfl

def put (Λ : Region) : Draw Λ →+ Config where
  toFun := draw Λ 0
  map_zero' := by ext <;> simp [draw,fill]
  map_add' _ _ := by ext <;> simp [draw,fill] <;> split <;> simp_all

lemma cont_put (Λ : Region) : Continuous (put Λ) :=
  (cont_draw Λ).comp (continuous_const.prodMk continuous_id)

lemma cont_take (Λ : Region) : Continuous (takeD Λ) := by
  unfold takeD; simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk]; fun_prop

lemma take_draw (z : Config) (t : Draw Λ) : takeD Λ (draw Λ z t) = t := by
  ext <;> simp [takeD,draw,fill]

def Forest (Λ : Region) (z : Config) := ∀ x ∈ Λ, z.2 (x,0) = 0

lemma forest_draw (z : Config) (t : Draw Λ) : Forest Λ (draw Λ z t) := by
  intro x hx; simp [draw,free,hx,edge_mem_iff,tail]

lemma outside_s (z : Config) (t : Draw Λ) (e) (he : e ∉ edges Λ) :
    (draw Λ z t).2 e = z.2 e := by simp [draw,free,he]

lemma inside_s (z : Config) (t : Draw Λ) (e) (he : e ∈ edges Λ) (hf : e ∉ free Λ) :
    (draw Λ z t).2 e = 0 := by simp [draw,hf,he]

lemma draw_inc {z : Config} (hz : Forest Λ z) (t : Draw Λ) :
    draw Λ z t = z + put Λ (-(takeD Λ z) + t) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext x; by_cases hx : x ∈ Λ <;> simp [put,takeD,draw,fill,hx]
  · funext e; by_cases he : e ∈ edges Λ <;> simp [put,takeD,draw,fill,he]
  · funext e
    by_cases he : e ∈ edges Λ
    · by_cases hf : e ∈ free Λ
      · simp [put,takeD,draw,hf]
      · obtain ⟨x,i⟩ := e
        simp [free,he] at hf
        obtain ⟨rfl,hx⟩ := hf
        simp [put,takeD,draw,free,hx,he,hz x hx]
    · simp [put,outside_s _ _ _ he]

lemma ng_inc (n : T → ℤ) (z y : Config) :
    gaugeN n (z+y) = z + gaugeN n y := by
  refine Prod.ext (Prod.ext rfl ?_) ?_ <;> funext e <;>
    simp only [gaugeN,Prod.snd_add,Prod.fst_add,Pi.add_apply] <;> abel

lemma reseat (h : Λ ⊆ Δ) (t : Draw Λ) (n : T → ℤ) (hn : ∀ x, x ∉ Δ → n x = 0)
    (ht : ∀ x ∈ Δ, (put Λ t).2 (x,0) + (n (x+a) - n x) = 0) :
    put Δ (takeD Δ (gaugeN n (put Λ t))) = gaugeN n (put Λ t) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext x
    by_cases hx : x ∈ Δ
    · simp [put,takeD,draw,fill,hx]
    · simp [put,takeD,draw,fill,hx,gaugeN,mt (@h x) hx]
  · funext e
    by_cases he : e ∈ edges Δ
    · simp [put,takeD,draw,fill,he]
    · have hs := mt (@edge_sub Λ Δ h e) he
      have ho := he; rw [edge_mem_iff,not_or] at ho
      simp [put,takeD,draw,fill,he,gaugeN,hs,hn _ ho.1]
  · funext e
    by_cases he : e ∈ edges Δ
    · by_cases hf : e ∈ free Δ
      · simp [put,takeD,draw,hf]
      · change (draw Δ 0 _).2 e = _
        rw [inside_s _ _ e he hf]
        obtain ⟨x,i⟩ := e
        simp [free,he] at hf
        obtain ⟨rfl,hx⟩ := hf
        simpa [gaugeN,head,tail] using (ht x hx).symm
    · have hs := mt (@edge_sub Λ Δ h e) he
      have ho := he; rw [edge_mem_iff,not_or] at ho
      change (draw Δ 0 _).2 e = (gaugeN n (draw Λ 0 t)).2 e
      simp [outside_s _ _ _ he,gaugeN,outside_s _ _ _ hs,hn _ ho.1,hn _ ho.2]

/-- The correction depends only on discrete turn increments. -/
def fixTree (hΔ : IsBox Δ) (t : Draw Λ) : T → ℤ :=
  (tree_section hΔ (put Λ t).2).exists.choose

lemma corrected (h : Λ ⊆ Δ) (hΔ : IsBox Δ) (t : Draw Λ) :
    put Δ (takeD Δ (gaugeN (fixTree hΔ t) (put Λ t))) =
      gaugeN (fixTree hΔ t) (put Λ t) :=
  reseat h t _ (tree_section hΔ (put Λ t).2).exists.choose_spec.1
    (tree_section hΔ (put Λ t).2).exists.choose_spec.2

lemma cont_fixTree (hΔ : IsBox Δ) : Continuous (fixTree (Λ := Λ) hΔ) :=
  (continuous_of_discreteTopology (f := fun m : Discrete Λ => fixTree hΔ (m,0))).comp
    continuous_fst

end Melting.Infinite

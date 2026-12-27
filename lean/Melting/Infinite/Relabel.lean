import Melting.Infinite.Kernel
import Melting.Infinite.Tree

noncomputable section
open Orientation MeasureTheory
namespace Melting.Infinite

variable {Λ : Region} {w E β : ℝ} {F : Config → ℝ}

lemma adjust (hΛ : IsBox Λ) (n : T → ℤ) :
    ∃ k : T → ℤ, (∀ x, x ∉ Λ → k x = n x) ∧ ∀ x ∈ Λ, k (x+a) = k x := by
  obtain ⟨m,⟨hm,ht⟩,_⟩ := tree_section hΛ (fun e => n (head e) - n (tail e))
  refine ⟨n+m,fun x hx => by simp [hm x hx],fun x hx => ?_⟩
  have hh := ht x hx
  simp [head,tail] at hh
  simp only [Pi.add_apply]; omega

def inc (Λ : Region) (k : T → ℤ) : Discrete Λ := (takeD Λ (gaugeN k 0)).1

lemma draw_ng (n k : T → ℤ) (hk : ∀ x, x ∉ Λ → k x = n x)
    (ht : ∀ x ∈ Λ, k (x+a) = k x) (z : Config) (t : Draw Λ) :
    draw Λ (gaugeN n z) (inc Λ k + t.1,t.2) = gaugeN k (draw Λ z t) := by
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · funext e
    by_cases he : e ∈ edges Λ
    · simp [draw,fill,inc,takeD,gaugeN,he]; abel
    · have ho := he; rw [edge_mem_iff,not_or] at ho
      simp [draw,fill,gaugeN,he,hk _ ho.1]
  · funext e
    by_cases he : e ∈ edges Λ
    · by_cases hf : e ∈ free Λ
      · simp [draw,inc,takeD,gaugeN,hf,add_comm]
      · obtain ⟨x,i⟩ := e
        simp [free,he] at hf
        obtain ⟨rfl,hx⟩ := hf
        simp [draw,gaugeN,free,head,tail,hx,he,ht x hx]
    · have ho := he; rw [edge_mem_iff,not_or] at ho
      simp [outside_s _ _ _ he,gaugeN,hk _ ho.1,hk _ ho.2]

def relabel (Λ : Region) (k : T → ℤ) : Draw Λ ≃ᵐ Draw Λ :=
  (MeasurableEquiv.addLeft (inc Λ k)).prodCongr (MeasurableEquiv.refl _)

lemma relabel_ref (Λ : Region) (k : T → ℤ) : MeasurePreserving (relabel Λ k) (ref Λ) (ref Λ) :=
  (Orientation.Infinite.count_equiv (MeasurableEquiv.addLeft (inc Λ k))).prod
    (MeasurePreserving.id _)

lemma num_ng (hΛ : IsBox Λ) (w E β : ℝ) (hF : Stable F) (n : T → ℤ) (z : Config) :
    (∫ t, ρ Λ w E β (gaugeN n z) t * F (draw Λ (gaugeN n z) t) ∂ref Λ) =
    ∫ t, ρ Λ w E β z t * F (draw Λ z t) ∂ref Λ := by
  obtain ⟨k,hk,ht⟩ := adjust hΛ n
  rw [← (relabel_ref Λ k).integral_comp' (fun t => ρ Λ w E β (gaugeN n z) t *
    F (draw Λ (gaugeN n z) t))]
  apply integral_congr_ae
  filter_upwards with t
  have hd : draw Λ (gaugeN n z) (relabel Λ k t) = gaugeN k (draw Λ z t) :=
    draw_ng n k hk ht z t
  simp only [ρ,weight,hd,hF _ _,ng_energy]

lemma mass_ng (hΛ : IsBox Λ) (w E β : ℝ) (n : T → ℤ) (z : Config) :
    massAt Λ w E β (gaugeN n z) = massAt Λ w E β z := by
  simpa [massAt] using num_ng hΛ w E β (F := fun _ => 1) (fun _ _ => rfl) n z

lemma stable_K (hΛ : IsBox Λ) (w E β : ℝ) (hF : Stable F) :
    Stable (fun z => K Λ w E β z F) := by
  intro n z
  change K Λ w E β (gaugeN n z) F = _
  rw [K,num_ng hΛ w E β hF,mass_ng hΛ]; rfl

end Melting.Infinite

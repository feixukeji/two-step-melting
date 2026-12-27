import Melting.Lower.Kernel

noncomputable section
open Orientation Real Finset
open scoped Classical
namespace Melting.Lower

variable {Λ : Region}

lemma draw_sub (x y : Draw Λ) : draw Λ 0 (x-y) = draw Λ 0 x - draw Λ 0 y := by
  refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun e => ?_)) (funext fun e => ?_)
  · by_cases h : i ∈ Λ <;> simp [draw,fill,h]
  · by_cases h : e ∈ edges Λ <;> simp [draw,fill,h]
  · by_cases h : e ∈ free Λ <;> simp [draw,h]

lemma draw_active (t : Draw Λ) : Active Λ (draw Λ 0 t) := by
  refine ⟨fun e he => by simp [draw,fill,he],?_,inactive_B (t.1.1,t.2)⟩
  intro e he
  have hh : e ∉ free Λ := fun h => he (mem_filter.mp h).1
  simp [draw,hh]

lemma sub_B (x y : Config) : B (x-y).1 = B x.1 - B y.1 := by
  have he (i) : u (x-y).1 i = u x.1 i - u y.1 i := by ext <;> simp [u,cart]; all_goals ring
  funext e
  simp only [B,d,he]
  simp only [B,d,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,lat_sub]
  abel

lemma sub_c (x y : Config) (f) : c (x-y) f = c x f - c y f := by
  simp only [c,curl,Prod.snd_sub,Pi.sub_apply]; split <;> abel

lemma sub_burgers (x y : Config) (f) : burgers (x-y) f = burgers x f - burgers y f := by
  simp only [burgers,curl,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,sub_smul]
  split <;> abel

lemma sub_Q (x y : Config) (f) : Q (x-y) f = Q x f - Q y f := by
  rw [Q,Q,Q,sub_burgers,sub_c,sub_smul]
  abel

lemma sub_P (x y : Config) (e) : P (B (x-y).1) e = P (B x.1) e - P (B y.1) e := by
  rw [sub_B]; simp [P,dot]; ring

lemma energy_eq (Λ : Region) (w E : ℝ) (z : Config) :
    energy Λ w E z = (∑ e ∈ edges Λ, P (B z.1) e ^ 2)/2 +
      w*(∑ f ∈ faces Λ, Orientation.sq (lat (Q z f))) + E*∑ f ∈ faces Λ, (c z f : ℝ)^2 := by
  simp only [energy,action,localQ_eq,curl_cast,c]

variable [d₀ : Regime]

lemma charge_sub (x y : Config) : charge (x-y) = charge x - charge y := by
  funext f
  cases h : d₀.scalar <;> ext <;> simp [charge,h,sub_burgers,sub_c]

lemma rows_sub (Λ : Region) (β K : ℝ) (x y : Config) (i : Slot Λ) :
    rows Λ β K (x-y) i = rows Λ β K x i - rows Λ β K y i := by
  rcases i with i|i
  · change √β * P (B (x-y).1) i = _
    rw [sub_P,mul_sub]; rfl
  · rcases i with i|i <;> cases h : d₀.scalar <;>
      simp [rows,pack,included,h,sub_Q,lat_sub] <;> ring

lemma obs_sub (Λ : Region) (β K : ℝ) (s : Slot Λ → ℝ) (H : Face → V) (k : Face → ℝ)
    (x y : Config) :
    observable Λ β K s H k (x-y) = observable Λ β K s H k x - observable Λ β K s H k y := by
  simp only [observable,charge_sub,map_sub,rows_sub,mul_sub,sum_sub_distrib]
  ring

lemma factor {β w : ℝ} (hb : 0 < β) (hw : 0 < w) (E : ℝ) (z : Config) :
    weight Λ w E β z = exp (-(∑ i, rows Λ β (β*w) z i ^ 2) / 2) *
      ∏ f ∈ faces Λ, exp (-penalty (if d₀.scalar then β*E else β*w) (β*E) f (charge z f)) := by
  rw [weight,energy_eq,← exp_sum,← exp_add,sum_neg_distrib]
  have he : ∑ i, rows Λ β (β*w) z i ^ 2 =
      β * (∑ e ∈ edges Λ, P (B z.1) e ^ 2) + (2*(β*w)) *
        ∑ f ∈ faces Λ, Orientation.sq (included (fun g => lat (Q z g)) f) := by
    simp only [rows,pow_two,pack_dot,mul_sum]
    congr 1
    · exact sum_congr rfl fun e _ => by rw [mul_mul_mul_comm,← pow_two,sq_sqrt hb.le]
    · apply sum_congr rfl
      intro f _
      simp only [Orientation.sq,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      simp only [← pow_two,mul_pow,sq_sqrt (show 0 ≤ 2*(β*w) by positivity)]
      ring
  rw [he]
  simp only [penalty,local_charge,sum_add_distrib,← mul_sum]
  cases h : d₀.scalar <;> simp [h,charge,included] <;> ring
end Melting.Lower

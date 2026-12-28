import Melting.Fine.Upper.Raise
import Melting.Upper.Rotation

/-! Endpoint averaging gives an exact face energy identity. The
auxiliary displacement is corrected by the adjoint curl, so no estimate
on second differences of the height is needed for domination. -/
noncomputable section
open Orientation Real Finset
open Melting.Upper.Block
namespace Melting.Fine.Upper

def rot (H : T → ℝ) (e : Edge) :=
  ((H (head e)+H (tail e))/2) • J (dir e)
def grad (H : T → ℝ) (e : Edge) := H (head e)-H (tail e)
def dirichlet (Λ : Region) (H : T → ℝ) := ∑ e ∈ edges Λ, grad H e ^2
def stress (H : T → ℝ) := dual (curl (rot H))
def adj (v : V) : V := (v.1,v.1/2+area*v.2)
def speed (w : ℝ) := w / (1+24*w)
def turn (w : ℝ) (H : T → ℝ) (e : Edge) :=
  Strain.coords (rot H e) - speed w • adj (stress H e)
def rate (w β : ℝ) := β*(1+24*w)/π
def action (Λ : Region) (w β : ℝ) (H : T → ℝ) :=
  1 + β*w/4 * dirichlet Λ H

lemma rot_P (H : T → ℝ) (e : Edge) : P (rot H) e = 0 := by simp [P,rot,dot,J]; ring

lemma rot_face (H : T → ℝ) (f : Face) :
    8 * Orientation.sq (curl (rot H) f) =
      incidence (fun e => grad H e ^2) (-(fun e => grad H e ^2)) f := by
  obtain ⟨x,k⟩ := f
  have hs := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  cases k <;> simp [rot,curl,grad,incidence,head,tail,Orientation.sq,J,dot,add_right_comm x b a]
  · linear_combination (H (x+b)-H (x+a+b))^2/2 * hs
  · linear_combination (H x-H (x+a))^2/2 * hs

variable {Λ : Region} {H : T → ℝ} {w β : ℝ}
lemma rot_out (h : ∀ x ∉ Λ, H x = 0) (e : Edge) (he : e ∉ edges Λ) :
    rot H e = 0 := by
  rw [edge_mem_iff,not_or] at he
  simp [rot,h _ he.1,h _ he.2]

lemma grad_out (h : ∀ x ∉ Λ, H x = 0) (e : Edge) (he : e ∉ edges Λ) :
    grad H e = 0 := by
  rw [edge_mem_iff,not_or] at he
  simp [grad,h _ he.1,h _ he.2]

lemma rot_energy (h : ∀ x ∉ Λ, H x = 0) :
    4 * (∑ f ∈ faces Λ, Orientation.sq (curl (rot H) f)) ≤ dirichlet Λ H := by
  have ht := Hot.incidence_bound (Λ := Λ) (fun e => grad H e^2)
    (fun _ => sq_nonneg _) (fun e he => by rw [grad_out h e he]; norm_num)
  simp_rw [← rot_face,← mul_sum] at ht
  unfold dirichlet; linarith

lemma work (X : BondArray Λ) (H : T → ℝ) :
    ∑ e : ↥(edges Λ), dot (adj (stress H e)) (Strain.coords (X e)) =
    ∑ f ∈ faces Λ, dot (curl (rot H) f) (curl (extendB Λ X) f) := by
  have hx (e) (he : e ∉ edges Λ) : extendB Λ X e = 0 := by simp [extendB_apply,he]
  have hs : Function.HasFiniteSupport (extendB Λ X) := (edges Λ).finite_toSet.subset
    fun e he => by_contra fun hn => he (hx e hn)
  have he := Orientation.adjoint (curl (rot H)) hs
  rw [finsum_eq_sum_of_support_subset _ (s := faces Λ)
      (fun f hf => by_contra fun hn => hf (by simp [inactive_curl _ hx f hn,dot])),
    finsum_eq_sum_of_support_subset _ (s := edges Λ)
      (fun e he => by_contra fun hn => he (by simp [hx _ hn,dot]))] at he
  rw [he,← sum_attach (edges Λ),univ_eq_attach]
  apply sum_congr rfl
  intro e _
  simp only [extendB_apply,e.property,↓reduceDIte]
  change dot (adj (stress H e)) (Strain.coords (X e)) = dot (stress H e) (X e)
  have hh (v u : V) : dot (adj v) u = dot v (cart u) := by simp [adj,dot,area,cart]; ring
  rw [hh,show cart (Strain.coords (X e)) = X e from cart_latticeCoords _]

lemma raw_lower (hw : 0 < w) (hb : 0 < β) (X : BondArray Λ) (H : T → ℝ) (t : ℝ) :
    β/2 * elasticSq Λ X + β*w*curlSq Λ X +
      (2*t*β*w)*(∑ f ∈ faces Λ, dot (curl (rot H) f) (curl (extendB Λ X) f)) ≤
      π*rate w β * ∑ e : ↥(edges Λ),
        Strain.size (Strain.coords (X e) + t • speed w • adj (stress H e)) := by
  have hh := Strain.comparison hw hb 0 ((X,0) : Strain.Aug Λ)
  rw [Strain.source_eval,Strain.target_eval] at hh
  simp only [zero_smul,sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,
    Strain.rate] at hh
  rw [← work,rate,mul_div_cancel₀ _ pi_ne_zero]
  apply le_trans (add_le_add_left hh _)
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  let v := adj (stress H e)
  let u := Strain.coords (X e)
  have he : 2*t*β*w = β*(1+24*w)*(2*t*speed w) := by
    unfold speed; field_simp
  rw [he,mul_assoc (β*(1+24*w)) (2*t*speed w),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change Strain.size u + 2*t*speed w * dot v u ≤ Strain.size (u+t • speed w • v)
  simp only [Strain.size,dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linarith only [sq_nonneg (t*speed w*v.1),sq_nonneg (t*speed w*v.2)]

theorem dominates (hw : 0 < w) (hb : 0 < β) (h : ∀ x ∉ Λ, H x = 0) :
    Dominates Λ w β (rate w β) (action Λ w β H) (turn w H) := by
  rintro ⟨Y,t⟩
  let L : BondArray Λ := fun e => rot H e
  let X := Y - t • L
  have hy : Y = X+t • L := (sub_add_cancel _ _).symm
  have hl : extendB Λ L = rot H := by
    funext e
    by_cases he : e ∈ edges Λ
    · rw [extendB_apply,dite_eq_left he]
    · simp [extendB_apply,he,rot_out h _ he]
  have he : elasticSq Λ Y = elasticSq Λ X := by
    rw [hy,elastic_eval,elastic_eval,map_add,map_smul,hl]
    apply sum_congr rfl
    intro e _
    congr 1
    have hp := rot_P H e
    simp [P,dot] at hp ⊢
    linarith only [congrArg (fun x => t*x) hp]
  have hc : curlSq Λ Y = curlSq Λ X +
      2*t*(∑ f ∈ faces Λ, dot (curl (rot H) f) (curl (extendB Λ X) f)) +
      t^2*(∑ f ∈ faces Λ, Orientation.sq (curl (rot H) f)) := by
    rw [hy,curl_eval,curl_eval,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro f _
    have ht : curl (extendB Λ (X+t • L)) f =
        curl (extendB Λ X) f + t • curl (rot H) f := by
      have hh := map_add (curlRow Λ f) X (t • L)
      rw [map_smul] at hh
      simpa [curlRow,hl] using hh
    rw [ht]; simp [Orientation.sq,dot]; ring
  have hr (e : ↥(edges Λ)) : Strain.coords (Y e) - t • turn w H e =
      Strain.coords (X e) + t • speed w • adj (stress H e) := by
    rw [hy,Pi.add_apply,Pi.smul_apply,map_add,map_smul,turn,smul_sub]
    change _ + t • Strain.coords (rot H e) - _ = _
    abel
  rw [old_eval,new_eval]
  simp only [he,hc,raw,hr,action]
  linarith only [raw_lower hw hb X H t,mul_le_mul_of_nonneg_left (rot_energy h)
    (show 0 ≤ β*w*t^2 by positivity)]

end Melting.Fine.Upper

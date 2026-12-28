import Melting.Fine.Scalar.Deletion
import Melting.Upper.Prune

/-! Möbius coefficients of the logarithm. A fixed ordering of the
edges gives a consistent holomorphic branch on each deletion set. -/
noncomputable section
open Orientation Real Finset Melting.Upper.Prune
open scoped Classical
namespace Melting.Fine.Scalar.Gas
open Melting.Fine.Upper (Connected SetE)

def delta (S : SetE) (f : SetE → ℂ) := ∑ D ∈ S.powerset, (-1:ℂ)^(S \ D).card * f D

variable {w : SetE → ℂ} {S A B : SetE} {e : Edge}

lemma delta_insert (he : e ∉ S) (f : SetE → ℂ) :
    delta (insert e S) f = delta S (fun D => f (insert e D)) - delta S f := by
  rw [delta,sum_powerset_insert he,add_comm,delta,delta,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro D hd
  have hn := notMem_mono (mem_powerset.mp hd) he
  have h₁ : insert e S \ D = insert e (S \ D) := by ext i; by_cases hi : i = e <;> simp [hi,hn]
  have h₂ : insert e S \ insert e D = S \ D := by ext i; by_cases hi : i = e <;> simp [hi,he]
  rw [h₁,h₂,card_insert_of_notMem (by simp [he]),pow_succ]; ring

lemma invert (S : SetE) (f : SetE → ℂ) : ∑ A ∈ S.powerset, delta A f = f S := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [delta]
  | @insert i S hi ih =>
    rw [sum_powerset_insert hi,sum_congr rfl (fun D hd =>
      delta_insert (notMem_mono (mem_powerset.mp hd) hi) f),sum_sub_distrib,ih,ih]
    ring

lemma delta_zero (he : e ∈ S) {f : SetE → ℂ}
    (h : ∀ D ⊆ S, f (insert e D) = f D) : delta S f = 0 := by
  rw [← insert_erase he,delta_insert (notMem_erase _ _),sub_eq_zero]
  exact sum_congr rfl fun D hd =>
    congrArg (_ * ·) (h D ((mem_powerset.mp hd).trans (erase_subset _ _)))

lemma delta_congr {f g : SetE → ℂ} (h : ∀ A ⊆ S, f A = g A) : delta S f = delta S g :=
  sum_congr rfl fun D hd => by rw [h D (mem_powerset.mp hd)]

lemma delta_add (S : SetE) (f g : SetE → ℂ) :
    delta S (fun D => f D + g D) = delta S f + delta S g := by
  simp only [delta,mul_add,sum_add_distrib]

lemma series_split (h : Good w S) (ha : A ⊆ S) (hb : B ⊆ S) (hf : Far A B) :
    series w (A ∪ B) = series w A * series w B := by
  unfold series
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [← sum_product']
  symm
  apply sum_bij (fun p _ => p.1 ∪ p.2)
  · rintro ⟨D,E⟩ hd
    obtain ⟨hd,he⟩ := mem_product.mp hd
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hd) (mem_powerset.mp he))
  · have aux (p : SetE × SetE) (hp : p ∈ A.powerset ×ˢ B.powerset) :
        ((p.1 ∪ p.2) ∩ A,(p.1 ∪ p.2) ∩ B) = p := by
      obtain ⟨h₁,h₂⟩ := mem_product.mp hp
      have h₃ := mem_powerset.mp h₁
      have h₄ := mem_powerset.mp h₂
      rw [union_inter_distrib_right,inter_eq_left.mpr h₃,
        disjoint_iff_inter_eq_empty.mp (hf.disjoint.symm.mono_left h₄),union_empty,
        union_inter_distrib_right,inter_eq_left.mpr h₄,
        disjoint_iff_inter_eq_empty.mp (hf.disjoint.mono_left h₃),empty_union]
    intro p hp q hq he
    exact (aux p hp).symm.trans ((congrArg (fun S => (S ∩ A,S ∩ B)) he).trans (aux q hq))
  · intro D hD
    refine ⟨(D ∩ A,D ∩ B),mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩,?_⟩
    exact (inter_union_distrib_left D A B).symm.trans (inter_eq_left.mpr (mem_powerset.mp hD))
  · intro p hp
    obtain ⟨ht,hu⟩ := mem_product.mp hp
    have hx := mem_powerset.mp ht
    have hy := mem_powerset.mp hu
    exact (h.split _ (hx.trans ha) _ (hy.trans hb) fun i hi j hj => hf i (hx hi) j (hy hj)).symm

def idE : Edge → ℕ := Encodable.encode
lemma inj_idE : Function.Injective idE := Encodable.encode_injective
def pre (S : SetE) (i : Edge) := earlier idE S i
lemma pre_sub (S : SetE) (i : Edge) : pre S i ⊆ S := filter_subset _ _
lemma not_pre (S : SetE) (i : Edge) : i ∉ pre S i := by simp [pre,earlier]

def ratio (w : SetE → ℂ) (S : SetE) (i : Edge) :=
  series w (insert i S) / series w S
def lg (w : SetE → ℂ) (S : SetE) := ∑ i ∈ S, Complex.log (ratio w (pre S i) i)

lemma Good.ne (h : Good w S) : series w S ≠ 0 := h.stability.1.1

lemma Good.close (h : Good w (insert e S)) (he : e ∉ S) : ‖ratio w S e - 1‖ ≤ 1/2 := by
  have hh := h.stability.2 e (mem_insert_self _ _)
  rw [erase_insert he] at hh
  have hp := (h.mono (subset_insert e S)).ne
  rw [ratio,div_sub_one hp,norm_div,div_le_iff₀ (norm_pos_iff.mpr hp)]
  linarith

lemma Good.slit (h : Good w (insert e S)) (he : e ∉ S) : ratio w S e ∈ Complex.slitPlane := by
  simpa only [add_sub_cancel] using right_half (h.close he)

lemma Good.norm_log (h : Good w S) : ‖lg w S‖ ≤ S.card := by
  have hi (i) (hi : i ∈ S) : ‖Complex.log (ratio w (pre S i) i)‖ ≤ 1 := by
    have hh := (h.mono (insert_subset hi (pre_sub _ _))).close (not_pre _ _)
    have ht := Complex.norm_log_one_add_half_le_self hh
    rw [add_sub_cancel] at ht
    linarith
  exact (norm_sum_le _ _).trans ((sum_le_sum hi).trans_eq (by simp))

lemma Good.real (h : Good w S)
    (hr : ∀ D ⊆ S, (series w D).im = 0 ∧ 0 < (series w D).re) :
    lg w S = (log (series w S).re : ℂ) := by
  have hh := telescope idE inj_idE (fun D => log (series w D).re) ∅ S
  simp only [empty_union,series,powerset_empty,sum_singleton,h.empty,Complex.one_re,log_one,
    sub_zero] at hh
  have h' : (∑ i ∈ S, (log (series w (insert i (pre S i))).re - log (series w (pre S i)).re))
      = log (series w S).re := hh
  rw [lg,← h',Complex.ofReal_sum]
  apply sum_congr rfl
  intro i hi
  let D := pre S i
  have hd := pre_sub S i
  have he := insert_subset hi hd
  have hv (A) (ha : A ⊆ S) : ((series w A).re : ℂ) = series w A :=
    Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hr _ ha).1)
  rw [← log_div (hr _ he).2.ne' (hr _ hd).2.ne',
    Complex.ofReal_log (div_pos (hr _ he).2 (hr _ hd).2).le,Complex.ofReal_div,hv _ he,hv _ hd]
  rfl

end Melting.Fine.Scalar.Gas

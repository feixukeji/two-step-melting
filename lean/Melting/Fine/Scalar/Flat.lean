import Melting.Fine.Scalar.Column

/-! The five flat channels are in the long-wavelength range. The
two constant total-curl channels are exactly orthogonal to it. -/
noncomputable section
open Orientation Finset Real Filter Melting.Upper.Block
open scoped RealInnerProductSpace Classical
namespace Melting.Fine.Scalar
local notation "ρ" => Melting.Upper.grid

variable {w β r : ℝ} {n : ℕ}
def flat (c : Cell) := c - facesVec (middle c)
def uniformB (X : Fin 3 → V) (e : Edge) := X e.2

lemma up_apply (c : Cell) (j : Bool) (i : Axis) : coord (up c j) i = c (.inr (j,i)) := by
  fin_cases i <;> rfl

lemma flat_preimage (hw : 0 < w) (hb : 0 < β) (c : Cell) :
    ∃ X : Fin 3 → V, ∀ x, out w β (uniformB X) x = flat c := by
  let b := fun i : Fin 3 => c (.inl i)/√β
  let Z := (√(2*β*w))⁻¹ • (up c true-middle c)
  let t := (2*b 1-(b 0-2*b 2-Z.1))/√3+Z.2
  let U : V := (b 0,t)
  let W : V := (-2*b 2,0)
  let X : Fin 3 → V := ![U,U+W-Z,W]
  have h (x : T) (i : Fin 3) : P (uniformB X) (x,i) = b i := by
    fin_cases i <;> simp [P,uniformB,X,U,W,dir,dot,head,tail,lat,cart,a,b,t,Orientation.b]
    all_goals field_simp; ring
  have h₁ (x : T) (j : Bool) :
      √(2*β*w) • curl (uniformB X) (x,j) = up c j-middle c := by
    have hz : √(2*β*w) • Z = up c true-middle c := smul_inv_smul₀ (by positivity) _
    cases j
    · rw [show curl (uniformB X) (x,false) = -Z by simp [curl,uniformB,X]; abel,
        smul_neg,hz]
      unfold middle; module
    · rw [show curl (uniformB X) (x,true) = Z by simp [curl,uniformB,X],hz]
  refine ⟨X,fun x => ?_⟩
  funext i
  cases i with
  | inl i =>
    simp [out,h,flat,facesVec,faceBlock,b,mul_div_cancel₀ _ (by positivity : √β ≠ 0)]
  | inr j =>
    have hh := congrArg (fun v => coord v j.2) (h₁ x j.1)
    rw [show coord (up c j.1 - middle c) j.2 =
      coord (up c j.1) j.2-coord (middle c) j.2 by simp [coord]; split <;> rfl,
      up_apply] at hh
    simpa [out,flat,facesVec,faceBlock,coord] using hh

lemma coord_norm (v : V) (i : Axis) : |coord v i| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  unfold coord; split
  · exact norm_fst_le _
  · exact norm_snd_le _

lemma curl_norm {X : Edge → V} {B : ℝ} (h : ∀ e, ‖X e‖ ≤ B) (f : Face) :
    ‖curl X f‖ ≤ 3*B := by
  simp only [curl]
  split
  · apply (norm_sub_le _ _).trans
    exact (add_le_add ((norm_add_le _ _).trans (add_le_add (h _) (h _))) (h _)).trans_eq (by ring)
  · apply (norm_sub_le _ _).trans
    exact (add_le_add ((norm_sub_le _ _).trans (add_le_add (h _) (h _))) (h _)).trans_eq (by ring)

def packet (X : Fin 3 → V) (n : ℕ) (a : T → ℝ) : Bonds n :=
  fun e => a e.val.1 • X e.val.2

lemma packet_error {a : T → ℝ} (X : Fin 3 → V)
    (x : ↥(pad n)) (i : Channel) {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ e : Edge, ρ x e.1 ≤ 1 →
      |(if e ∈ edges (domain n) then a e.1 else 0) - a x| ≤ δ) :
    |energyMap n w β (packet X n a) (x,i) - a x * out w β (uniformB X) x i| ≤
      √(2*β*w)*(3*(δ*‖X‖))+√β*(2*(δ*‖X‖)) := by
  let v := extendB _ (packet X n a)
  have hv (e) : v e = (if e ∈ edges (domain n) then a e.1 else 0) • X e.2 := by
    by_cases he : e ∈ edges (domain n) <;> simp [v,extendB_apply,he,packet]
  let u := fun e : Edge => if ρ x e.1 ≤ 1 then v e - a x • X e.2 else 0
  have hu (e) : ‖u e‖ ≤ δ*‖X‖ := by
    unfold u; split
    next he =>
      rw [hv,← sub_smul,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (h _ he) (norm_le_pi_norm _ _) (norm_nonneg _) hd
    rw [norm_zero]; positivity
  have he (j : Bool) : curl u (x,j) = curl v (x,j) - a x • curl (uniformB X) (x,j) := by
    have h₁ : ρ x (x.val+Orientation.a) ≤ 1 := by simp [Melting.Upper.grid_le,Orientation.a]
    have h₂ : ρ x (x.val+b) ≤ 1 := by simp [Melting.Upper.grid_le,b]
    cases j <;> simp [curl,u,uniformB,h₁,h₂,smul_add,smul_sub] <;> abel
  cases i with
  | inl i =>
    apply le_add_of_nonneg_of_le (by positivity)
    change |√β*P v (x,i) - a x * (√β*P (uniformB X) (x,i))| ≤ _
    rw [mul_left_comm (a x.val),← mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    rw [show P v (x,i)-a x*P (uniformB X) (x,i) = P u (x,i) by
      simp [P,u,uniformB,dot]; ring]
    have ht (j : Axis) : |coord (dir (x,i)) j * coord (u (x,i)) j| ≤ δ*‖X‖ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (coord_small (dir_sq _) j)).trans
        ((coord_norm _ _).trans (hu _))
    rw [two_mul]
    exact (abs_add_le _ _).trans (add_le_add (ht 0) (ht 1))
  | inr j =>
    apply le_add_of_le_of_nonneg _ (by positivity)
    have hh := (coord_norm _ j.2).trans (curl_norm hu (x,j.1))
    rw [he] at hh
    change |√(2*β*w)*coord (curl v (x,j.1)) j.2 -
      a x * (√(2*β*w)*coord (curl (uniformB X) (x,j.1)) j.2)| ≤ _
    rw [mul_left_comm (a x.val),← mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    by_cases he' : j.2 = 0 <;> simpa [coord,he'] using hh

def flatField (c : Cell) := repeatCell (fun _ => flat c)
def trialField (w β : ℝ) (X : Fin 3 → V) (a : Point → T → ℝ) : Family :=
  fun s _ => energyMap _ w β (packet X _ (a s))

lemma flat_trial (hw : 0 < w) (hb : 0 < β) (c : Cell) {a} (ha : Slow a) :
    ∃ X, Near (trialField w β X a) (act (wave a) (flatField c)) := by
  obtain ⟨X,hX⟩ := flat_preimage hw hb c
  let C := √(2*β*w)*(3*‖X‖)+√β*(2*‖X‖)
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨X,fun ε he => ?_⟩
  obtain ⟨δ,hδ,_,hh⟩ := choose_small (6*C) (half_pos he)
  filter_upwards [ha.small 1 _ hδ,eventually_border 2 (C*2) (half_pos he)] with s ht hs
  apply le_trans _ (show 6*(C*δ)+border s.2.1 2*(C*2) ≤ ε by linarith only [hh,hs.2])
  apply rms_strip (by positivity) (by positivity) hs.1
  · rintro ω ⟨x,i⟩ hx
    change |energyMap _ w β (packet X _ (a s)) (x,i)-a s x*flat c i| ≤ _
    rw [← hX x]
    apply le_trans (packet_error X x i hδ.le _)
    · unfold C; exact le_of_eq (by ring)
    intro e he
    have hm : e ∈ edges (domain s.2.1) := (edge_mem_iff _ _).mpr
      (.inl (hx.site ((Melting.Upper.grid_triangle _ e.1 _).trans
        (Nat.add_le_add he (tail_grid e)))))
    rw [ite_eq_left hm,abs_sub_comm]
    exact ht _ _ he
  · rintro ω ⟨x,i⟩ _
    change |energyMap _ w β (packet X _ (a s)) (x,i)-a s x*flat c i| ≤ _
    rw [← hX x]
    apply le_trans (packet_error X x i (by norm_num : (0:ℝ) ≤ 2) _)
    · unfold C; exact le_of_eq (by ring)
    intro e _
    apply (abs_sub _ _).trans
    have hi := ha.bound s x
    have hj := ha.bound s e.1
    split
    · linarith
    · rw [abs_zero]; linarith

lemma const_slow : Slow (fun _ _ => 1) :=
  ⟨fun _ _ => by simp,fun _ _ he => .of_forall fun _ _ _ _ => by simpa using he.le⟩
lemma act_one (F : Family) : act (wave (fun _ _ => 1)) F = F := by
  funext s ω; ext i
  exact one_mul _

namespace Parameters
variable (p : Parameters w β r)
def projection : Ops := fixed fun n => (p.A n).proj
def referenceOp : Ops := fixed fun n => (p.A n).localCov
lemma projection_le : Nonexpanding p.projection := fun _ => p.norm_proj
lemma feedback_eq (F : Family) :
    act p.feedback F = act p.projection F - act p.referenceOp F := rfl

lemma flat_wave (c : Cell) {a} (ha : Slow a) :
    Near (act p.projection (act (wave a) (flatField c))) (act (wave a) (flatField c)) := by
  obtain ⟨X,hX⟩ := flat_trial p.hw p.hb c ha
  have hh := hX.symm.act p.projection_le
  have he : act p.projection (trialField w β X a) = trialField w β X a := by
    funext s ω; exact (p.A s.2.1).proj_K (packet X s.2.1 (a s))
  rw [he] at hh
  exact hh.trans hX

lemma flat_fixed (c : Cell) : Near (act p.projection (flatField c)) (flatField c) := by
  simpa only [act_one] using p.flat_wave c const_slow

lemma constant_face (e : V) (n : ℕ) : (p.A n).proj (faceVec n e) = 0 := by
  have he : source n w β (fun _ => e) = √(2*β*w) • faceVec n e := by
    ext i; rfl
  have hi (v : Bonds n) : ⟪faceVec n e,(p.A n).K v⟫ = 0 := by
    have hs : Function.HasFiniteSupport (extendB _ v) :=
      (edges (domain n)).finite_toSet.subset fun i hi => by_contra fun hn => hi (inactive v i hn)
    have hh := adjoint (fun _ => e) hs
    rw [finsum_eq_sum_of_support_subset _ (s := faces (domain n)) (by
      intro i h; exact by_contra fun hn => h (by simp [inactive_curl _ (inactive v) i hn,dot]))] at hh
    have hd (i : Edge) : dual (fun _ => e) i = 0 := by simp [dual]
    simp only [hd,show ∀ v, dot 0 v = 0 by simp [dot],finsum_zero] at hh
    have ht := source_inner p.hw p.hb (fun _ => e) v
    rw [hh,mul_zero,he,real_inner_smul_left] at ht
    have := p.hw; have := p.hb
    exact (mul_eq_zero.mp ht).resolve_left (by positivity)
  obtain ⟨v,hv⟩ := (p.A n).image_proj (faceVec n e)
  have hh := hi v
  rw [hv,Frame.proj_self,sq_eq_zero_iff,norm_eq_zero] at hh
  exact hh

end Parameters

end Melting.Fine.Scalar

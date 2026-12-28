import Melting.Fine.Scalar.Flat
import Melting.Fine.Trial

/-! Passing from the phases at triangle centers to cell phases, then
realizing the longitudinal cell wave by trial rotations. -/
noncomputable section
open Orientation Real Filter Finset Melting.Upper.Block
open Melting.Fine.Strain (trial lifted trial_control trial_interior heightBound)
open scoped Topology Classical RealInnerProductSpace
namespace Melting.Fine.Scalar

structure Tone (p q : ℝ → ℝ) : Prop where
  profile : Profile p q
  bound : ∀ x, |q x| ≤ 1
  primitive : ∀ x, |p x| ≤ 1
  lip : ∀ x y, |p x-p y| ≤ |x-y|

lemma cosine : Tone sin cos :=
  ⟨⟨hasDerivAt_sin,abs_cos_sub_cos_le⟩,abs_cos_le_one,abs_sin_le_one,abs_sin_sub_sin_le⟩
lemma sine : Tone (fun x => -cos x) sin :=
  ⟨⟨fun x => by have h := (hasDerivAt_cos x).neg; rw [neg_neg] at h; exact h,abs_sin_sub_sin_le⟩,
    abs_sin_le_one,fun x => by simpa using abs_cos_le_one x,
    fun x y => by rw [neg_sub_neg,abs_sub_comm]; exact abs_cos_sub_cos_le x y⟩

variable {w β r : ℝ} {n m : ℕ} {k : V} {p q : ℝ → ℝ}

def pulse (q : ℝ → ℝ) (s : Point) := profileAt q s.1
def strength (w β : ℝ) := √(2*β*w)
lemma strength_pos (hw : 0 < w) (hb : 0 < β) : 0 < strength w β := by unfold strength; positivity

lemma Tone.slow (h : Tone p q) : Slow (pulse q) := by
  refine ⟨fun _ _ => h.bound _,?_⟩
  intro d ε he
  have ht := length_limit.mul_const (2*(d:ℝ))
  rw [zero_mul] at ht
  apply eventually_k (P := fun k => ∀ x y, Melting.Upper.grid x y ≤ d →
    |profileAt q k x - profileAt q k y| ≤ ε)
  filter_upwards [ht.eventually_lt_const he] with k hk
  intro x y hx
  have hr : radius x y ≤ 2*(d:ℝ) := by
    apply (radius_box _ _).trans
    rw [← Melting.Upper.grid_int,Int.cast_natCast]; gcongr
  apply (h.profile.lip _ _).trans
  apply le_trans _ hk.le
  apply le_trans _ (mul_le_mul_of_nonneg_left hr (show 0 ≤ length k from sqrt_nonneg _))
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
  rw [sq_abs,mul_pow,sq_sqrt (sq_nonneg' _),sq_sqrt (sq_nonneg' _),
    show dot k (lat x) - dot k (lat y) = dot k (lat x-lat y) by simp [dot]; ring]
  exact sq_dot_le _ _

def signal (w β : ℝ) (q : ℝ → ℝ) (e : Point → V) : Family :=
  fun s _ => source _ w β (planeTest q s.1 (e s))
def plane (q : ℝ → ℝ) (e : Point → V) := act (wave (pulse q)) (repeatFace e)

lemma cell_phase (h : Tone p q) (k : V) (f : Face) :
    |phaseAt q k f - profileAt q k f.1| ≤ 2*length k := by
  obtain ⟨x,j⟩ := f
  have hh := vertices_near x
  rw [abs_sub_comm]
  apply (h.profile.lip _ _).trans
  cases j
  · have ha : Orientation.sq (lat x - lat (x+a)) ≤ 1 := by
      rw [← lat_sub,show x-(x+a) = -a by abel]
      norm_num [Orientation.sq,dot,lat,cart,a]
    exact (abs_sub_le _ (dot k (lat (x+a))) _).trans
      ((add_le_add (dot_dist k ha) (dot_dist k hh.2.2.2.1)).trans_eq (two_mul _).symm)
  · exact (dot_dist k hh.1).trans (le_mul_of_one_le_left (sqrt_nonneg _) (by norm_num))

lemma signal_near (h : Tone p q) (w β : ℝ) {e : Point → V}
    (he : ∀ᶠ s in bulk, Orientation.sq (e s) = 1) :
    Near (signal w β q e) (strength w β • plane q e) := by
  intro ε hε
  have ht := length_limit.const_mul (6*strength w β*2)
  rw [mul_zero] at ht
  filter_upwards [he,eventually_k (ht.eventually_lt_const hε)] with s hs hk
  apply le_trans _ hk.le
  rw [show 6*strength w β*2*length s.1 = 6*(strength w β*(2*length s.1)) by ring]
  have hh : 0 ≤ strength w β := sqrt_nonneg _
  have hl : 0 ≤ length s.1 := sqrt_nonneg _
  apply rms_uniform (by positivity)
  intro ω i
  obtain ⟨x,i|⟨j,i⟩⟩ := i
  · change |strength w β * 0 - strength w β * (_ * 0)| ≤ _
    simpa using mul_nonneg hh (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hl)
  · have hc := (mul_le_of_le_one_right (abs_nonneg _) (coord_small hs i)).trans
      (cell_phase h s.1 (x,j))
    have hu := mul_le_mul_of_nonneg_left hc hh
    rw [← abs_mul,← abs_of_nonneg hh,← abs_mul,sub_mul,mul_sub,abs_of_nonneg hh] at hu
    cases j <;> fin_cases i <;> exact hu

lemma near_size (F : Family) (C : ℝ) (h : ∀ᶠ s in bulk, rms (F s) ≤ C*length s.1) :
    Near F 0 := by
  intro ε he
  have ht := length_limit.const_mul C
  rw [mul_zero] at ht
  filter_upwards [h,eventually_k (ht.eventually_lt_const he)] with s hs hu
  rw [Pi.zero_apply,sub_zero]
  exact hs.trans hu.le

lemma trial_entry (H : Edge → ℝ) (g : Face → V) (x : ↥(pad n)) (i : Channel) {B : ℝ}
    (hb : 0 ≤ B) (hc : ∀ j, Orientation.sq (Strain.defect H g (domain n) (x,j)) ≤ B^2) :
    |(source n w β g - energyMap n w β (lifted H _)) (x,i)| ≤ strength w β*B := by
  have hs : 0 ≤ strength w β := sqrt_nonneg _
  cases i with
  | inl i =>
    have he (e) : P (extendB (domain n) (lifted H _)) e = 0 := by
      by_cases he : e ∈ edges (domain n)
      · simp [extendB_apply,he,lifted,Strain.rot,P,J,dot]; ring
      · simp [inactive _ _ he,P,dot]
    simp [source,faceBlock,energyMap,out,he]
    exact mul_nonneg hs hb
  | inr i =>
    obtain ⟨j,i⟩ := i
    have ht : |coord (Strain.defect H g (domain n) (x,j)) i| ≤ B := by
      apply (sq_le_sq₀ (abs_nonneg _) hb).mp
      rw [sq_abs]
      apply le_trans _ (hc j)
      generalize Strain.defect _ _ _ _ = u
      simp only [coord,Orientation.sq,dot]
      split <;> nlinarith [sq_nonneg u.1,sq_nonneg u.2]
    have he := mul_le_mul_of_nonneg_left ht hs
    rw [← abs_of_nonneg hs,← abs_mul,abs_of_nonneg hs] at he
    cases j <;> fin_cases i <;> simp [source,faceBlock,energyMap,out,Strain.defect,curlRow,strength,coord,mul_sub]
      at he ⊢ <;> exact he

lemma longitudinal_near (h : Tone p q) (w β : ℝ) :
    Near (signal w β q ray)
      (fun s _ => energyMap _ w β (lifted (trial p s.1) _)) := by
  intro ε he
  have ht := length_limit.const_mul (6*strength w β*4)
  rw [mul_zero] at ht
  rw [often]
  filter_upwards [ht.eventually_lt_const (half_pos he),self_mem_nhdsWithin] with k hs hk
  have hh := trial_control hk h.primitive h.lip
  let B := √(Strain.wall k)
  have hl := (border_limit 1).mul_const (strength w β*B)
  rw [zero_mul] at hl
  filter_upwards [hl.eventually_lt_const (half_pos he),eventually_ge_atTop 2] with n hn hn'
  filter_upwards with m
  have hc : 0 ≤ strength w β := sqrt_nonneg _
  have hd : 0 ≤ length k := sqrt_nonneg _
  have hb : 0 ≤ B := sqrt_nonneg _
  apply le_trans _ (show 6*(strength w β*(4*length k))+border n 1*(strength w β*B) ≤ ε by
    linarith only [hs,hn])
  apply rms_strip (by positivity) (by positivity) hn'
  · rintro ω ⟨x,i⟩ hx
    apply trial_entry _ _ _ _ (by positivity)
    intro j
    have h₀ := hx.site (z := x.val+a) (by simp [Melting.Upper.grid_le,a])
    have h₁ := hx.site (z := x.val+b) (by simp [Melting.Upper.grid_le,b])
    have hm : x.val ∈ Strain.inner 0 n := by
      simp [domain,box_mem,Strain.inner,a,b] at h₀ h₁ ⊢; omega
    rw [mul_pow,length_sq]
    exact (trial_interior hk h.profile 0 n (x,j) hm).trans_eq (by norm_num)
  · rintro ω ⟨x,i⟩ _
    apply trial_entry _ _ _ _ hb
    intro j
    rw [show B^2 = _ from sq_sqrt (Strain.wall_nn k)]
    let X := extendB (domain n) (lifted (trial p k) _)
    have hm (e) : Orientation.sq (X e) ≤ heightBound k ^ 2 := by
      by_cases ht : e ∈ edges (domain n)
      · rw [show X e = trial p k e • J (dir e) by simp [X,extendB_apply,ht,lifted,Strain.rot],
          show Orientation.sq (trial p k e • J (dir e)) =
            trial p k e^2*Orientation.sq (J (dir e)) by simp [Orientation.sq,dot]; ring,
          dir_unit,mul_one]
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hh.bounded e) 2
      · simpa [X,inactive _ _ ht] using sq_nonneg (heightBound k)
    have hu : Orientation.sq (planeTest q k (direction k) (x,j)) ≤ 1 := by
      rw [show Orientation.sq (planeTest q k (direction k) (x,j)) =
        phaseAt q k (x,j)^2*Orientation.sq (direction k) by simp [planeTest,Orientation.sq,dot]; ring,
        direction_unit hk,mul_one]
      simpa [phaseAt] using pow_le_pow_left₀ (abs_nonneg _) (h.bound (dot k (center (x,j)))) 2
    change Orientation.sq (planeTest q k (direction k) (x,j)-curl X (x,j)) ≤ _
    rw [sub_eq_add_neg]
    apply (sq_add_bound _ _).trans
    rw [show Orientation.sq (-curl X (x,j)) = Orientation.sq (curl X (x,j)) by simp [Orientation.sq,dot]]
    unfold Strain.wall
    linarith only [hu,Strain.curl_tri _ hm (x,j)]

end Melting.Fine.Scalar

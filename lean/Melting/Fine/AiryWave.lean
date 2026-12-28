import Melting.Fine.Free
import Orientation.Infinite.Window
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A transverse plane wave is the rotated gradient of a scalar wave.
Use its nodal affine interpolant as a discrete Airy potential. -/
noncomputable section
open Orientation Real
namespace Melting.Fine

structure Profile (p q : ℝ → ℝ) : Prop where
  der : ∀ x, HasDerivAt p (q x) x
  lip : ∀ x y, |q x - q y| ≤ |x-y|

variable {p q : ℝ → ℝ}

lemma Profile.linear (hp : Profile p q) (x y z r : ℝ)
    (hx : |x-z| ≤ r) (hy : |y-z| ≤ r) :
    |p y - p x - q z * (y-x)| ≤ 2*r^2 := by
  have H (a b : ℝ) (ha : |a-z| ≤ r) (hb : |b-z| ≤ r) (h : a < b) :
      |p b - p a - q z * (b-a)| ≤ 2*r^2 := by
    have hc : Continuous p := continuous_iff_continuousAt.mpr fun t => (hp.der t).continuousAt
    obtain ⟨c,⟨hc₁,hc₂⟩,he⟩ := exists_hasDerivAt_eq_slope p q h hc.continuousOn
      (fun c _ => hp.der c)
    rw [eq_div_iff (sub_pos.mpr h).ne'] at he
    rw [← he,← sub_mul,abs_mul]
    rw [abs_le] at ha hb
    have hr : 0 ≤ r := by linarith
    have h₁ := (hp.lip c z).trans (show |c-z| ≤ r by rw [abs_le]; constructor <;> linarith)
    have h₂ : |b-a| ≤ 2*r := by rw [abs_le]; constructor <;> linarith
    exact (mul_le_mul h₁ h₂ (abs_nonneg _) hr).trans_eq (by ring)
  rcases lt_trichotomy x y with h|h|h
  · exact H _ _ hx hy h
  · subst y; simp; positivity
  · rw [← abs_neg,show -(p y - p x - q z * (y-x)) = p x - p y - q z * (x-y) by ring]
    exact H _ _ hy hx h

lemma dot_dist {u v : V} (k : V) (hu : Orientation.sq (u-v) ≤ 1) :
    |dot k u - dot k v| ≤ √(Orientation.sq k) := by
  apply le_sqrt_of_sq_le
  rw [sq_abs,show dot k u - dot k v = dot k (u-v) by simp [dot]; ring]
  exact (sq_dot_le _ _).trans (mul_le_of_le_one_right (sq_nonneg' _) hu)

def profileAt (p : ℝ → ℝ) (k : V) := fun x : T => p (dot k (lat x))
def phaseAt (q : ℝ → ℝ) (k : V) := fun f : Face => q (dot k (center f))

lemma Profile.side (hp : Profile p q) (k : V) (f : Face) (x y : T)
    (hx : Orientation.sq (lat x-center f) ≤ 1)
    (hy : Orientation.sq (lat y-center f) ≤ 1) :
    |profileAt p k y - profileAt p k x - phaseAt q k f * dot k (lat (y-x))| ≤
      2*Orientation.sq k := by
  have hh := hp.linear _ _ _ _ (dot_dist k hx) (dot_dist k hy)
  rw [sq_sqrt (sq_nonneg' _),show dot k (lat y) - dot k (lat x) = dot k (lat (y-x)) by
    simp [dot]; ring] at hh
  exact hh

lemma vertices_near (x : T) :
    Orientation.sq (lat x-center (x,true)) ≤ 1 ∧
    Orientation.sq (lat (x+a)-center (x,true)) ≤ 1 ∧
    Orientation.sq (lat (x+b)-center (x,true)) ≤ 1 ∧
    Orientation.sq (lat (x+a)-center (x,false)) ≤ 1 ∧
    Orientation.sq (lat (x+b)-center (x,false)) ≤ 1 ∧
    Orientation.sq (lat (x+a+b)-center (x,false)) ≤ 1 := by
  have h := sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  simp only [center,Bool.false_eq_true,↓reduceIte,lat_add,Orientation.sq,dot,
    Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [show lat a = (1,0) by norm_num [lat,a,cart],
    show lat b = (1/2,√3/2) by norm_num [lat,b,cart]]
  dsimp
  constructor <;> repeat' first | constructor | linarith only [h]

private lemma grad_error (r s t : ℝ) (k : V)
    (ha : |r-t*dot k (lat a)| ≤ 2*Orientation.sq k)
    (hb : |s-t*dot k (lat b)| ≤ 2*Orientation.sq k) :
    Orientation.sq (J (planeGrad r s) - t • J k) ≤ 16*Orientation.sq k ^ 2 := by
  let u := r-t*dot k (lat a)
  let v := s-t*dot k (lat b)
  have hu : u^2 ≤ (2*Orientation.sq k)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hv : v^2 ≤ (2*Orientation.sq k)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
  have he : J (planeGrad r s) - t • J k = J (planeGrad u v) := by
    have h : √(3:ℝ) ≠ 0 := by positivity
    ext <;> simp [u,v,J,planeGrad,dot,lat,cart,a,b]
    · field_simp; ring
  rw [he]
  have hq : Orientation.sq (J (planeGrad u v)) = u^2+(2*v-u)^2/3 := by
    simp only [Orientation.sq,J,planeGrad,dot,neg_sq,← pow_two,div_pow,
      sq_sqrt (by norm_num : (0:ℝ) ≤ 3),add_comm]
  rw [hq]
  linarith only [hu,hv,sq_nonneg (u+v)]

lemma Profile.approx (hp : Profile p q) (k : V) (f : Face) :
    Orientation.sq (airyField (profileAt p k) f - phaseAt q k f • J k) ≤
      16 * Orientation.sq k ^ 2 := by
  obtain ⟨x,c⟩ := f
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := vertices_near x
  cases c
  · apply grad_error
    · simpa [add_right_comm x a b] using hp.side k _ _ _ h₄ h₅
    · simpa using hp.side k _ _ _ h₃ h₅
  · apply grad_error
    · simpa using hp.side k _ _ _ h₀ h₁
    · simpa using hp.side k _ _ _ h₀ h₂

lemma sq_add_bound (u v : V) :
    Orientation.sq (u+v) ≤ 2*Orientation.sq u + 2*Orientation.sq v := by
  simp [Orientation.sq,dot]; linarith [sq_nonneg (u.1-v.1),sq_nonneg (u.2-v.2)]

lemma Profile.stress (hp : Profile p q) (k : V) (e : Edge) :
    airyStress (profileAt p k) e ^ 2 ≤ 128*Orientation.sq k ^ 2 := by
  let D := airyField (profileAt p k)
  let H := fun f => phaseAt q k f • J k
  let l := leftFace e
  let r := rightFace e
  have hh : Orientation.sq (H l - H r) ≤ Orientation.sq k ^ 2 := by
    have hd : |phaseAt q k l-phaseAt q k r| ≤ √(Orientation.sq k) :=
      (hp.lip _ _).trans (dot_dist k (Infinite.center_dist e))
    have ht := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs,sq_sqrt (sq_nonneg' _)] at ht
    have he (a b : ℝ) : Orientation.sq (a • J k - b • J k) =
        (a-b)^2 * Orientation.sq k := by simp [Orientation.sq,dot,J]; ring
    unfold H
    rw [he,pow_two (Orientation.sq k)]
    exact mul_le_mul_of_nonneg_right ht (sq_nonneg' _)
  apply (sq_dot_le _ _).trans
  rw [dir_sq,one_mul,Infinite.dual_eq]
  change Orientation.sq (D l - D r) ≤ _
  have hd : Orientation.sq (H r - D r) ≤ 16*Orientation.sq k ^ 2 := by
    rw [show Orientation.sq (H r - D r) = Orientation.sq (D r - H r) by
      simp [Orientation.sq,dot]; ring]
    exact hp.approx k r
  have hl : Orientation.sq (D l - H l) ≤ 16*Orientation.sq k ^ 2 := hp.approx k l
  rw [show D l - D r = D l - H l + ((H l - H r) + (H r - D r)) by abel]
  apply (sq_add_bound _ _).trans
  linarith only [hl,hh,hd,sq_add_bound (H l-H r) (H r-D r),sq_nonneg (Orientation.sq k)]

end Melting.Fine

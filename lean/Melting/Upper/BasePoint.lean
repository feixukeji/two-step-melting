import Melting.Upper.Cutoff

/-! Real base points of the analytic angular integrand. The real field
X and the scalar prefactor are fixed by the original Gaussian variable. -/
noncomputable section
open Orientation Real MeasureTheory Finset
namespace Melting.Upper.Twist
open Gaussian

variable {m n : ℕ} {κ K C t : ℝ} (hk : 1 ≤ κ) (hu : κ ≤ K) (H : Parameters K t C n)

abbrev Faces (m : ℕ) := FaceSet m → CV
abbrev RealFaces (m : ℕ) := FaceSet m → V

def raw (Y : Field m) := liftArray (D Y)
def translated (hk : 1 ≤ κ) (hu : κ ≤ K) (t : ℝ) (n : ℕ) (X : Bonds m) (q : Faces m) :=
  X - (t:ℂ) • adjoint (MatrixAt m) (tiltArray hk hu n q)
def centeredAt (hk : 1 ≤ κ) (hu : κ ≤ K) (t : ℝ) (n : ℕ) (X : Bonds m) (q : Faces m) :=
  q = incidence (MatrixAt m) X - faceMatrix t (MatrixAt m) (tiltArray hk hu n q)
def scalar (hk : 1 ≤ κ) (hu : κ ≤ K) (t : ℝ) (n : ℕ) (q : Faces m) :=
  scalarFactor hk hu n t (MatrixAt m) q * peakFactor (hex m) t

structure Base (hk : 1 ≤ κ) (hu : κ ≤ K) (t : ℝ) (n : ℕ) (Y : Field m) where
  u : RealFaces m
  X : Field m
  curl : incidence (MatrixAt m) (liftArray X) = liftArray u
  shift : liftArray X = translated hk hu t n (raw Y) (liftArray u)

def basePoint (H : Parameters K t C n) (Y : Field m) : Base hk hu t n Y :=
  Classical.choice (show Nonempty (Base hk hu t n Y) from by
    obtain ⟨X,q,hq,he⟩ := real_center hk hu H (D Y)
    exact ⟨⟨q,fun e => X e,hq,he⟩⟩)

variable {hk : 1 ≤ κ} {hu : κ ≤ K} {Y : Field m} {A B : Bonds m} {q v : Faces m}

lemma Base.center (p : Base hk hu t n Y) : centeredAt hk hu t n (raw Y) (liftArray p.u) := by
  have h := p.curl.symm
  rw [p.shift,translated,map_sub,map_smul] at h
  exact h

include H in
lemma center_diff (ha : centeredAt hk hu t n A q) (hb : centeredAt hk hu t n B v)
    (hq : InTube n K q) (hv : InTube n K v) :
    ‖q-v‖ ≤ 2*‖incidence (MatrixAt m) (A-B)‖ := by
  have h := (coarse_small (hex m) K H.ht H.hn H.width_ok H.row).half hk hu hq hv
  let M := faceMatrix t (MatrixAt m)
  have he : q-v = incidence (MatrixAt m) (A-B) - (M (tiltArray hk hu n q)-M (tiltArray hk hu n v)) := by
    unfold centeredAt at ha hb
    rw [map_sub]
    exact (congrArg₂ (· - ·) ha hb).trans (by unfold M; abel)
  have h' := norm_sub_le (incidence (MatrixAt m) (A-B))
    (M (tiltArray hk hu n q)-M (tiltArray hk hu n v))
  rw [← he] at h'
  unfold M at *
  linarith only [h,h']

include H in
lemma center_unique (ha : centeredAt hk hu t n A q) (hb : centeredAt hk hu t n A v)
    (hq : InTube n K q) (hv : InTube n K v) : q = v := by
  have h := center_diff H ha hb hq hv
  simpa [sub_eq_zero] using h

variable (p : Base hk hu t n Y)

lemma Base.site_eq (p : Base hk hu t n Y) (ht : 0 < t) (hn : 0 < n)
    (χ : Disp (hex m) → ℂ) :
    smoothed (hex m) κ t n (D Y) χ =
      scalar hk hu t n (liftArray p.u) *
        residualIntegral (hex m) hk hu n t (extend (edges (hex m)) p.X) χ := by
  let X := extend (edges (hex m)) p.X
  have hX : (fun e : EdgeSet m => X e) = p.X := by
    funext e; simp [X,extend,e.prop]
  have hq (f : FaceSet m) : liftArray p.u f = faceArg (hex m) (liftArray X) f := by
    have hi (e) (he : e ∉ edges (hex m)) : liftR (X e) = 0 := by simp [X,extend,he]
    have h₁ := incidence_curl (hex m) _ hi
    have hh : truncate (edges (hex m)) (liftArray X) = liftArray X := by
      funext e; by_cases he : e ∈ edges (hex m) <;> simp [truncate,he,liftArray,hi]
    rw [faceArg,hh]
    have he : (fun e : EdgeSet m => liftR (X e)) = liftArray p.X := congrArg liftArray hX
    rw [he,p.curl] at h₁
    exact congrFun h₁ f
  have hi (i : Slip (hex m)) (z : Disp (hex m)) :
      bare (hex m) κ t n (raw Y) (-i,z) =
      scalar hk hu t n (liftArray p.u) * residualWeight hk hu n t X z i := by
    have h := factor hk hu hn ht (MatrixAt m) _ (raw Y) _ _ _ (tube_real p.u _ _) p.curl
      (sample_incidence _ (-i,z)) p.shift
    have h' := heat_sample ht i z X
    rw [hX] at h'
    rw [bare_eq,h,h',residualWeight,prod_subtype (faces (hex m)) (fun _ => Iff.rfl)]
    simp only [sample_charge,hq,scalar]
    ring
  rw [smoothed,residualIntegral,← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  change χ z * (∫ i : Slip (hex m), bare (hex m) κ t n (raw Y) (i,z) ∂Measure.count) = _
  rw [← integral_neg_eq_self (fun i => bare (hex m) κ t n (raw Y) (i,z))]
  simp_rw [hi,integral_const_mul]
  exact mul_left_comm _ _ _

include H in
lemma Base.factor (p : Base hk hu t n Y) :
    Wreal κ t n Y = ‖scalar hk hu t n (liftArray p.u)‖ * Z hk hu n t p.X ∧
    (‖scalar hk hu t n (liftArray p.u)‖:ℂ) = scalar hk hu t n (liftArray p.u) := by
  have he := p.site_eq H.ht H.hn (fun _ => 1)
  rw [residual_partition hk hu H] at he
  obtain ⟨a,ha,h⟩ := scalar_pos hk hu H.hn (MatrixAt m) t p.u
  have hp := peak_pos H.ht
  have hr : scalar hk hu t n (liftArray p.u) =
      ((a * peak t^(edges (hex m)).card:ℝ):ℂ) := by
    rw [scalar,h,peakFactor]; push_cast; rfl
  have hz : 0 < a * peak t^(edges (hex m)).card := by positivity
  rw [Wreal,he,hr,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz,Complex.re_ofReal_mul,
    Complex.ofReal_re]
  exact ⟨rfl,rfl⟩

end Melting.Upper.Twist

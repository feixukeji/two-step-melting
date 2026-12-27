import Orientation.Joint.Patch

/-! From a jet on lattice sites to the actual discrete Airy stress. -/
noncomputable section
open Real
namespace Orientation.Joint

def potentialOf (u : Jet) (x : T) := (u x).1
def fieldOf (u : Jet) := airyField (potentialOf u)
def stressOf (u : Jet) := airyStress (potentialOf u)
def onSlope (l : Slope) := J (planeGrad (l a) (l b))

lemma corners (x : T) :
    dist (x+a) x ≤ 1 ∧ dist (x+b) x ≤ 1 ∧ dist (x+a+b) x ≤ 1 := by
  rw [add_assoc]
  norm_num [dist_eq_norm,Prod.norm_def,a,b]

lemma adj_dist (e : Edge) :
    dist (leftFace e).1 e.1 ≤ 1 ∧ dist (rightFace e).1 e.1 ≤ 1 := by
  obtain ⟨x,i⟩ := e
  fin_cases i <;> norm_num [leftFace,rightFace,dist_eq_norm,a,b,Prod.norm_def]

lemma stress_eq (u : Jet) (e : Edge) :
    stressOf u e = dot (dir e) (fieldOf u (leftFace e) - fieldOf u (rightFace e)) := by
  obtain ⟨x,i⟩ := e
  fin_cases i <;> simp [stressOf,fieldOf,airyStress,dual,leftFace,rightFace]

variable {u v : Jet} {f : Face} {e : Edge}

lemma field_flat (hv : flat v)
    (hh : ∀ x, dist x f.1 ≤ 1 → u x = v x) : fieldOf u f = onSlope (v 0).2 := by
  have he (x : T) (hx : dist x f.1 ≤ 1) :
      potentialOf u x = (v 0).1 + (v 0).2 x := by
    rw [potentialOf,hh x hx,← show tangentJet v 0 x = v x from congrFun (hv 0) x]
    simp [tangentJet,affineJet]
  obtain ⟨h₁,h₂,h₃⟩ := corners f.1
  simp only [fieldOf,airyField,affineGrad,he _ h₁,he _ h₂,he _ h₃,he f.1 (by simp),onSlope]
  split <;> simp [map_add]

lemma stress_flat (hv : flat v)
    (hh : ∀ x, dist x e.1 ≤ 2 → u x = v x) : stressOf u e = 0 := by
  have he (f : Face) (hf : dist f.1 e.1 ≤ 1) : fieldOf u f = onSlope (v 0).2 :=
    field_flat hv fun x hx => hh x (by linarith [dist_triangle x f.1 e.1])
  rw [stress_eq,he _ (adj_dist e).1,he _ (adj_dist e).2,sub_self]
  simp [dot]

private lemma grad_bound {H : ℝ} (hu : SmoothOn e.1 2 u H) (hp : 0 ≤ H)
    (hf : dist f.1 e.1 ≤ 1) :
    ∃ r s : ℝ, fieldOf u f = J (planeGrad r s) ∧
      |r - (u e.1).2 a| ≤ 8*H ∧ |s - (u e.1).2 b| ≤ 8*H := by
  have he (x : T) (hx : dist x f.1 ≤ 1) : |err u e.1 x| ≤ 4*H := by
    have hh : dist x e.1 ≤ 2 := by linarith [dist_triangle x f.1 e.1]
    apply (hu.rem _ _ (by simp) hh).trans
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hh 2) hp]
  have diff (x y : T) (hx : dist x f.1 ≤ 1) (hy : dist y f.1 ≤ 1) (d : T) (hd : y-x = d) :
      |potentialOf u y - potentialOf u x - (u e.1).2 d| ≤ 8*H := by
    rw [← hd,show potentialOf u y - potentialOf u x - (u e.1).2 (y-x) =
      err u e.1 y - err u e.1 x by simp [potentialOf,err]; ring]
    exact (abs_sub _ _).trans (by linarith [he x hx,he y hy])
  obtain ⟨h₁,h₂,h₃⟩ := corners f.1
  simp only [fieldOf,airyField,affineGrad]
  split
  · exact ⟨_,_,rfl,diff _ _ (by simp) h₁ a (by abel),diff _ _ (by simp) h₂ b (by abel)⟩
  · exact ⟨_,_,rfl,diff _ _ h₂ h₃ a (by abel),diff _ _ h₁ h₃ b (by abel)⟩

theorem stress_bound {H : ℝ} (hu : SmoothOn e.1 2 u H) :
    stressOf u e ^ 2 ≤ 3000*H^2 := by
  have hp : 0 ≤ H := by
    have h := hu.rem e.1 (e.1+a) (by simp) ((corners _).1.trans (by norm_num))
    have he : dist (e.1+a) e.1 = 1 := by norm_num [dist_eq_norm,Prod.norm_def,a]
    rw [he,one_pow,mul_one] at h
    exact (abs_nonneg _).trans h
  obtain ⟨r,s,h₁,h₂,h₃⟩ := grad_bound hu hp (adj_dist e).1
  obtain ⟨r',s',h₄,h₅,h₆⟩ := grad_bound hu hp (adj_dist e).2
  rw [stress_eq,h₁,h₄]
  apply (sq_dot_le _ _).trans
  rw [dir_sq,one_mul]
  have hx : |r-r'| ≤ 16*H := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h₂,abs_le.mp h₅]
  have hy : |-( (2*s-r)/√3) - -((2*s'-r')/√3)| ≤ 48*H := by
    rw [← neg_div,← neg_div,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < √3),
      div_le_iff₀ (by positivity)]
    have hsq : 1 ≤ √3 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg 3]
    apply le_trans _ (le_mul_of_one_le_right (by positivity) hsq)
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hx,abs_le.mp h₃,abs_le.mp h₆]
  have h₇ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h₈ := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at h₇ h₈
  simp only [sq,dot,J,planeGrad,Prod.fst_sub,Prod.snd_sub]
  linarith only [h₇,h₈,sq_nonneg H]

end Orientation.Joint

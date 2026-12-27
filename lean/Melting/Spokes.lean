import Melting.Gauge

/-! Spoke-supported integer lifts for §7.2. Work in Γ units on slips, so
the actual slip is R times the first coordinate. -/
noncomputable section
open Orientation
namespace Melting.Hot

abbrev Field := (Edge → T) × (Edge → ℤ)

def qrow (z : Field) (f : Face) :=
  curl (fun e => z.1 e - z.2 e • head e) f + curl z.2 f • base f

def toConfig (z : Field) : Config := ((0,fun e => R (z.1 e)),z.2)

lemma R_add (x y : T) : R (x+y) = R x + R y := by ext <;> simp [R] <;> ring
lemma R_mul (n : ℤ) (x : T) : R (n • x) = n • R x := by ext <;> simp [R] <;> ring

lemma Q_toConfig (z : Field) (f : Face) : Q (toConfig z) f = R (qrow z f) := by
  unfold Q burgers c qrow toConfig
  rw [R_add,R_mul]
  congr 1
  unfold curl; split <;> simp only [R_add,R_sub,R_mul]

def qmap : Field →+ (Face → T) where
  toFun := qrow
  map_zero' := by funext f; simp [qrow,curl]
  map_add' z z' := by
    funext f
    simp only [qrow,curl,Prod.fst_add,Prod.snd_add,Pi.add_apply]
    split <;> simp only [add_smul,sub_smul] <;> abel

lemma curl_one {M : Type} [AddCommGroup M] (e : Edge) (v : M) (f : Face) :
    curl (Pi.single e v) f =
      (if f = leftFace e then v else 0) - (if f = rightFace e then v else 0) := by
  obtain ⟨x,k⟩ := e
  obtain ⟨y,l⟩ := f
  fin_cases k <;> cases l <;>
    simp [curl,Pi.single_apply,leftFace,rightFace,eq_sub_iff_add_eq]

def spike (e : Edge) (v : T) (n : ℤ) : Field := (Pi.single e v,Pi.single e n)
def atom (f : Face) (v : T) : Face → T := Pi.single f v

lemma spike_image (e : Edge) (v : T) (n : ℤ) :
    qmap (spike e v n) =
      atom (leftFace e) (v - n • (head e - base (leftFace e))) -
      atom (rightFace e) (v - n • (head e - base (rightFace e))) := by
  have he : (fun i => (spike e v n).1 i - (spike e v n).2 i • head i) =
      Pi.single e (v - n • head e) := by
    funext i
    by_cases hi : i = e <;> simp [hi,spike,Pi.single_apply]
  funext f
  change qrow (spike e v n) f = _
  rw [qrow,he]
  simp only [spike,curl_one,atom,Pi.single_apply,Pi.sub_apply]
  have hn : leftFace e ≠ rightFace e := by
    obtain ⟨x,k⟩ := e
    fin_cases k <;> simp [leftFace,rightFace]
  by_cases hl : f = leftFace e
  · subst f; simp [hn,smul_sub]; abel
  by_cases hr : f = rightFace e
  · subst f; simp [hn.symm,smul_sub]; abel
  simp [hl,hr]

def On (x : T) (z : Field) := ∀ e, e ∉ starEdges x → z.1 e = 0 ∧ z.2 e = 0

lemma spike_on {x : T} {e : Edge} (h : e ∈ starEdges x) (v : T) (n : ℤ) :
    On x (spike e v n) := by
  intro i hi
  have hn : i ≠ e := fun he => hi (he.symm ▸ h)
  simp [spike,Pi.single_apply,hn]

lemma On.add {x : T} {z w : Field} (hz : On x z) (hw : On x w) : On x (z+w) := by
  intro e he; simp [(hz e he).1,(hz e he).2,(hw e he).1,(hw e he).2]

lemma On.mul {x : T} {z : Field} (hz : On x z) (n : ℤ) : On x (n • z) := by
  intro e he; simp [(hz e he).1,(hz e he).2]

def Can (x : T) (y : T) (f : Face) := ∃ z, On x z ∧ qmap z = atom f y

/-- Two spokes generate arbitrary data on the common downward face. -/
lemma seed (x y : T) : Can x y (x-a,false) := by
  let m := -y.1
  let n := -(y.1+y.2)
  refine ⟨spike (x,1) (m • b) m + spike (x-a,2) (n • b) n,
    (spike_on (by simp [starEdges]) _ _).add (spike_on (by simp [starEdges]) _ _),?_⟩
  rw [map_add,spike_image,spike_image]
  have h₁ : x+b-(x-a+b) = a := by abel
  have h₂ : x-a+b-(x-a) = b := by abel
  have h₃ : x+b-x=b := by abel
  have hy : m • b - m • a - n • b = y := by
    ext <;> simp [m,n,a,b] <;> ring
  simp [leftFace,rightFace,base,head,h₁,h₂,h₃,atom,Pi.single_zero]
  funext f
  by_cases hf : f = (x-a,false)
  · simp only [Pi.single_apply,hf,ite_true]; simpa [sub_eq_add_neg] using hy
  · simp [Pi.single_apply,hf]

lemma transfer (x y : T) (e : Edge) (he : e ∈ starEdges x) :
    Can x y (leftFace e) ↔ Can x y (rightFace e) := by
  have ht : qmap (spike e y 0) = atom (leftFace e) y - atom (rightFace e) y := by
    simp [spike_image]
  constructor
  · rintro ⟨z,hz,hq⟩
    refine ⟨z + (-1:ℤ) • spike e y 0,hz.add ((spike_on he _ _).mul _),?_⟩
    rw [map_add,map_zsmul,hq,ht,neg_one_smul]; abel
  · rintro ⟨z,hz,hq⟩
    refine ⟨z + spike e y 0,hz.add (spike_on he _ _),?_⟩
    rw [map_add,hq,ht]; abel

theorem local_inverse (x y : T) (f : Face) (hf : f ∈ starFaces x) : Can x y f := by
  have h₀ := seed x y
  have h₁ := (transfer x y (x,1) (by simp [starEdges])).mp h₀
  have h₂ := (transfer x y (x-a,2) (by simp [starEdges])).mpr h₀
  have h₃ := (transfer x y (x,0) (by simp [starEdges])).mp h₁
  have h₄ := (transfer x y (x-a,0) (by simp [starEdges])).mp h₂
  have h₅ := (transfer x y (x-b,2) (by simp [starEdges])).mpr h₃
  simp only [starFaces,Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h₁
  · exact h₂
  · exact h₅
  · exact h₄
  · exact h₃
  · exact h₀

end Melting.Hot

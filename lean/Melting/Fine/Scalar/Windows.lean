import Melting.Fine.Scalar.Spatial

/-! Agreement of input windows implies agreement of the truncated
interaction and of both its derivatives. -/
noncomputable section
open Orientation Real Finset Melting.Upper.Block
open Melting.Fine.Upper (SetE Connected parts part_mem)
open Melting.Upper (grid_le grid_self grid_triangle grid_symm square mem_square endpoints)
open scoped Classical RealInnerProductSpace
namespace Melting.Fine.Scalar
local notation "ρ" => Melting.Upper.grid

variable {n d m : ℕ} {x y : ↥(pad n)} {u v X Y : Output n}

def Deep {n : ℕ} (d : ℕ) (x : ↥(pad n)) := square x d ⊆ domain n
def Agree {n : ℕ} (d : ℕ) (x y : ↥(pad n)) (X Y : Output n) :=
  ∀ z : T, ρ x z ≤ d → ∀ i, fill n X z i = fill n Y (z+(y.val-x.val)) i

lemma Deep.mono (h : Deep d x) (hle : m ≤ d) : Deep m x :=
  (Melting.Upper.square_mono _ hle).trans h
lemma domain_pad (n : ℕ) : domain n ⊆ pad n := by
  intro z hz
  simp [domain,pad,box_mem] at hz ⊢
  omega

lemma Deep.site (h : Deep d x) {z} (hz : ρ x z ≤ d) : z ∈ domain n :=
  h (mem_square.mpr hz)
lemma Deep.step (h : Deep (d+m) x) (hz : ρ x y ≤ d) : Deep m y := by
  intro z h'
  exact h.site ((grid_triangle _ y _).trans (Nat.add_le_add hz (mem_square.mp h')))

lemma step_grid (x y z : T) : ρ y (z+(y-x)) = ρ x z := by
  simpa using tr_grid (y-x) x z

lemma Agree.line (h : Agree d x y X Y) (h' : Agree d x y u v) (c : ℝ) :
    Agree d x y (X+c • u) (Y+c • v) := by
  intro z hz i
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,h z hz i,h' z hz i]

def unit (n : ℕ) (i : Index n) := EuclideanSpace.basisFun (Index n) ℝ i
lemma unit_entry (i j : Index n) : unit n i j = if j = i then 1 else 0 := by
  simp [unit,eq_comm]

lemma fill_unit (x : ↥(pad n)) (i : Channel) (z : T) (j : Channel) :
    fill n (unit n (x,i)) z j = if z = x.val ∧ j = i then 1 else 0 := by
  by_cases hz : z ∈ pad n
  · rw [filled _ ⟨z,hz⟩,unit_entry]
    simp [Subtype.ext_iff]
  simp [fill,hz,show z ≠ x.val by rintro rfl; exact hz x.prop]

lemma agree_unit (d : ℕ) (x y : ↥(pad n)) (i : Channel) :
    Agree d x y (unit n (x,i)) (unit n (y,i)) := by
  intro z _ j
  simp only [fill_unit,show z+(y.val-x.val) = y.val ↔ z = x.val by
    rw [show z+(y.val-x.val) = (z-x.val)+y.val by abel,add_eq_right,sub_eq_zero]]

lemma loc_unit (S : Finset (Index n)) (i : Index n) :
    loc S (unit n i) = if i ∈ S then 1 else 0 := by
  by_cases hi : i ∈ S <;> simp [loc,unit_entry,hi,ite_pow]

namespace Gas
variable {w β r L : ℝ} {A : SetE} (h : Warm w β r L)

def reach (d : ℕ) := 3*d+14
def close (x : T) (d : ℕ) (A : SetE) :=
  Connected A ∧ A.card < d ∧ ∃ e ∈ A, ρ e.1 x ≤ A.card+6

lemma close.near (ha : close x d A) {e : Edge} (he : e ∈ A) :
    ρ x e.1 + (A.card+6) ≤ reach d := by
  obtain ⟨hc,hd,i,hi,hh⟩ := ha
  have ht := cluster_dist hc hi (y := tail e) (mem_biUnion.mpr ⟨e,he,by simp [endpoints]⟩)
  rw [grid_symm] at hh
  have hs := tail_grid e
  rw [grid_symm] at hs
  have h₁ := grid_triangle x.val i.1 (tail e)
  have h₂ := grid_triangle x.val (tail e) e.1
  unfold reach; omega

lemma close.inside (ha : close x d A) (hx : Deep (reach d) x) :
    verts A ⊆ domain n := by
  intro z hz
  obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
  have ht := ha.near hi
  apply hx.site
  apply (grid_triangle _ i.1 _).trans
  rcases mem_insert.mp hz with rfl|hz
  · have := tail_grid i; omega
  · rw [mem_singleton.mp hz]; have := head_grid i; omega

lemma close.tran (ha : close x d A) (y : ↥(pad n)) :
    close y d (tr (y.val-x.val) A) := by
  obtain ⟨hc,hd,e,he,hh⟩ := ha
  refine ⟨tr_conn _ hc,by rwa [tr_card],_,(tr_mem _ _ _).mpr he,?_⟩
  rw [tr_card,grid_symm,front,step_grid,grid_symm]; exact hh

def readRot (hw : 0 < w) (hb : 0 < β) (i : Fin 3) (a z : T) (v : Sheet) :=
  (recovery hw hb i a).choose (window _ z v)

lemma formula (hw : 0 < w) (hb : 0 < β) (n : ℕ) (A : SetE) (X : Output n) (e : Edge) :
    recovered hw hb n A X e =
    Strain.coords (((√β)⁻¹ * fill n X e.1 (.inl e.2)) • dir e +
      readRot hw hb e.2 (anchor n A-e.1) e.1 (fill n X) • J (dir e)) := rfl

lemma recover_translate (hx : Deep (reach d) x) (hy : Deep (reach d) y)
    (ha : close x d A) (he : Agree (reach d) x y X Y) (e : Edge) (hm : e ∈ A) :
    recovered h.p.hw h.p.hb n A X e =
      recovered h.p.hw h.p.hb n (tr (y.val-x.val) A) Y (front (y.val-x.val) e) := by
  let t := y.val-x.val
  have hu : anchor n (tr t A) = anchor n A + t := by
    rw [anchor,anchor,dite_eq_left (ha.inside hx),dite_eq_left ((ha.tran y).inside hy)]
    exact tr_corner t ha.1
  have hv := (anchor_spec ha.1 n).1 _ hm
  have hz (z : T) (h' : ρ e.1 z ≤ A.card+6) (j : Channel) :
      fill n X z j = fill n Y (z+t) j :=
    he _ ((grid_triangle _ e.1 _).trans (le_trans (Nat.add_le_add_left h' _) (ha.near hm))) _
  have hp : window (ρ 0 (anchor n A-e.1)) e.1 (fill n X) =
      window (ρ 0 (anchor n A-e.1)) (e.1+t) (fill n Y) := by
    funext z j
    have hg := mem_square.mp z.prop
    rw [← grid_sub] at hv
    change fill _ _ (z.val+e.1) j = fill _ _ (z.val+(e.1+t)) j
    rw [← add_assoc]
    apply hz
    rw [← grid_sub,add_sub_cancel_right]
    omega
  have hd : dir (front t e) = dir e := slide_dir _ _
  rw [formula,formula,hu,hd,show (front t e).1 = e.1+t from rfl,
    show (front t e).2 = e.2 from rfl,add_sub_add_right_eq_sub,hz e.1 (by simp),
    readRot,readRot,hp]

def analyticVal (n : ℕ) (A : SetE) (v : Output n) :=
  rule (domain n) r A (extract h.p.hw h.p.hb n A v) 0

lemma val_translate (hx : Deep (reach d) x) (hy : Deep (reach d) y)
    (ha : close x d A) (he : Agree (reach d) x y X Y) :
    analyticVal h n A X = analyticVal h n (tr (y.val-x.val) A) Y := by
  simp only [analyticVal,rule,map_zero]
  apply real_translate h.thin (ha.inside hx) ((ha.tran y).inside hy)
  intro e hm
  rw [extract_apply _ _ ha.1 _ _ hm,extract_apply _ _ (ha.tran y).1 _ _
    ((tr_mem _ _ _).mpr hm)]
  exact recover_translate h hx hy ha he e hm

def slope (n : ℕ) (A : SetE) (X u : Output n) :=
  deriv (fun t : ℝ => analyticVal h n A (X+t • u)) 0

lemma slope_translate (hx : Deep (reach d) x) (hy : Deep (reach d) y) (ha : close x d A)
    (he : Agree (reach d) x y X Y) (hu : Agree (reach d) x y u v) :
    slope h n A X u = slope h n (tr (y.val-x.val) A) Y v := by
  unfold slope
  congr 1
  exact funext fun t => val_translate h hx hy ha (he.line hu t)

lemma slope_eq (n : ℕ) (A : SetE) (X u : Output n) : slope h n A X u =
    Analytic.D (rule (domain n) r A) (extract h.p.hw h.p.hb n A u)
      (extract h.p.hw h.p.hb n A X) 0 := by
  simp only [slope,analyticVal,map_add,map_smul,Analytic.D]

lemma d_eq (n : ℕ) (A : SetE) (X u : Output n) :
    (rules h n A).d X u = (slope h n A X u).re := by rw [slope_eq]; rfl

lemma H_eq (n : ℕ) (A : SetE) (X u v : Output n) :
    (rules h n A).H X u v = (deriv (fun t : ℝ => slope h n A (X+t • v) u) 0).re := by
  simp only [slope_eq,map_add,map_smul]; rfl

end Gas
end Melting.Fine.Scalar

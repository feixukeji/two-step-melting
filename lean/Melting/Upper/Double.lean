import Melting.Upper.BlockTest

/-! A dyadic triangular section. The two halves of every old edge carry
the same value. Each of the three remaining edges of an old face is
determined by the required curl of the corner triangle it cuts off. -/
noncomputable section
open Orientation Finset
namespace Melting.Upper.Block

def cells (x : T) (k : Fin 4) : T :=
  if k = 0 then x+x else if k = 1 then x+x+a else if k = 2 then x+x+b else x+x+a+b
def baseCell (x : T) : T := (x.1/2,x.2/2)
def tag (x : T) : Fin 4 :=
  if x.2 % 2 = 0 then (if x.1 % 2 = 0 then 0 else 1) else if x.1 % 2 = 0 then 2 else 3

@[simp] lemma base_cells (x : T) (k : Fin 4) : baseCell (cells x k) = x := by
  fin_cases k <;> ext <;> norm_num [baseCell,cells,a,b] <;> omega

@[simp] lemma tag_cells (x : T) (k : Fin 4) : tag (cells x k) = k := by
  fin_cases k <;> norm_num [tag,cells,a,b] <;> split_ifs <;> omega

@[simp] lemma cells_eq (x : T) : cells (baseCell x) (tag x) = x := by
  ext <;> unfold tag <;> split_ifs <;> norm_num [baseCell,cells,a,b] <;> omega

def child (f : Face) (k : Fin 4) : Face :=
  if f.2 then (cells f.1 (if k = 3 then 0 else k),k != 3)
  else (cells f.1 (if k = 0 then 1 else if k = 1 then 2 else 3), decide (k = 3))

def parent (f : Face) : Face × Fin 4 :=
  let x := baseCell f.1
  let i := tag f.1
  if f.2 then (if i = 3 then ((x,false),3) else ((x,true),i))
  else if i = 0 then ((x,true),3) else ((x,false),if i = 1 then 0 else if i = 2 then 1 else 2)

@[simp] lemma parent_child (f : Face) (k : Fin 4) : parent (child f k) = (f,k) := by
  obtain ⟨x,c⟩ := f
  cases c <;> fin_cases k <;> norm_num [child,parent]

@[simp] lemma child_parent (f : Face) : child (parent f).1 (parent f).2 = f := by
  obtain ⟨x,c⟩ := f
  suffices ∀ y k, child (parent (cells y k,c)).1 (parent (cells y k,c)).2 = (cells y k,c) by
    simpa only [cells_eq] using this (baseCell x) (tag x)
  intro y k
  cases c <;> fin_cases k <;> norm_num [parent,child]

lemma parent_base (f : Face) : (parent f).1.1 = baseCell f.1 := by
  unfold parent; dsimp only; split_ifs <;> rfl

def half (v : V) := (1/2:ℝ) • v
def pieces (X : Edge → V) (Q : Face → Fin 4 → V) (x : T) (i : Fin 4) (j : Fin 3) : V :=
  let A := X (x,0)
  let B := X (x,1)
  let C := X (x,2)
  let D := X (x+a,1)
  let E := X (x+b,0)
  if i = 0 then if j = 0 then half A else if j = 1 then half B else half (B-A)+Q (x,true) 0
  else if i = 1 then if j = 0 then half A else if j = 1 then half (A+C)-Q (x,true) 1 else half C
  else if i = 2 then if j = 0 then half (B-C)+Q (x,true) 2 else if j = 1 then half B else half C
  else if j = 0 then half (D-C)-Q (x,false) 0 else if j = 1 then half (E+C)+Q (x,false) 1
    else half (D-E)-Q (x,false) 2

def double (X : Edge → V) (Q : Face → Fin 4 → V) (e : Edge) :=
  pieces X Q (baseCell e.1) (tag e.1) e.2

variable {X : Edge → V} {Q : Face → Fin 4 → V}

@[simp] lemma double_cells (X : Edge → V) (Q : Face → Fin 4 → V) (x : T) (i : Fin 4) (j : Fin 3) :
    double X Q (cells x i,j) = pieces X Q x i j := by simp [double]

lemma double_add (X Y : Edge → V) (Q R : Face → Fin 4 → V) :
    double (X+Y) (Q+R) = double X Q + double Y R := by
  funext e
  simp only [double,pieces,Pi.add_apply]
  split_ifs <;> unfold half <;> simp only [smul_add,smul_sub] <;> abel

lemma double_smul (r : ℝ) (X : Edge → V) (Q : Face → Fin 4 → V) :
    double (r • X) (r • Q) = r • double X Q := by
  funext e
  simp only [double,pieces,Pi.smul_apply]
  split_ifs <;> unfold half <;> module

private lemma plusA (x : T) (i : Fin 4) :
    cells x i + a = if i = 0 then cells x 1 else if i = 1 then cells (x+a) 0
      else if i = 2 then cells x 3 else cells (x+a) 2 := by
  fin_cases i <;> norm_num [cells] <;> abel
private lemma plusB (x : T) (i : Fin 4) :
    cells x i + b = if i = 0 then cells x 2 else if i = 1 then cells x 3
      else if i = 2 then cells (x+b) 0 else cells (x+b) 1 := by
  fin_cases i <;> norm_num [cells] <;> abel

set_option maxHeartbeats 650000 in
theorem double_curl (h : ∀ f, ∑ i, Q f i = curl X f) (f : Face) (i : Fin 4) :
    curl (double X Q) (child f i) = Q f i := by
  have hs : Q f 3 = curl X f - (Q f 0 + Q f 1 + Q f 2) := by
    rw [← h,Fin.sum_univ_four,add_sub_cancel_left]
  obtain ⟨x,c⟩ := f
  cases c <;> fin_cases i <;>
    simp [hs,child,curl,plusA,plusB,pieces,half] <;> module

lemma star_double (X : Edge → V) (Q : Face → Fin 4 → V) (e : Edge) (he : e ∈ starEdges 0) :
    double X Q e = half (X e) := by
  simp only [starEdges,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [double,pieces,baseCell,tag,a,b] <;> rfl

end Melting.Upper.Block

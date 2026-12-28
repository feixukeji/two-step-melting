import Melting.Fine.Scalar.Rms

/-! Discarding a strip of fixed width has vanishing mean-square cost. -/
noncomputable section
open Orientation Finset Real Filter
open Melting.Upper (grid_le grid_triangle grid_symm square mem_square card_square)
open scoped Topology RealInnerProductSpace Classical
namespace Melting.Fine.Scalar
local notation "ρ" => Melting.Upper.grid
variable {n m d : ℕ} {a b : ℝ} {X : Field n m}

def rim (n d : ℕ) := (univ : Finset (Index n)).filter fun i => ¬ Deep d i.1

lemma rim_card (n d : ℕ) (hn : 2*d ≤ n) :
    ((rim n d).card:ℝ) ≤ 100*(d+1:ℝ)*width n := by
  let core := box ((d:ℤ),d) (n-2*d)
  have hs : core ⊆ pad n := by
    intro z hz
    simp [core,box_mem,pad] at hz ⊢
    omega
  let e : (↥core × Channel) ↪ Index n :=
    ⟨fun i => (⟨i.1.val,hs i.1.prop⟩,i.2),by
      intro i j h
      exact Prod.ext (Subtype.ext (congrArg (fun i : Index n => i.1.val) h))
        (congrArg (fun i : Index n => i.2) h)⟩
  have hh : Disjoint (rim n d) (univ.map e) := by
    apply disjoint_right.mpr
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    intro h
    apply (mem_filter.mp h).2
    intro z hz
    have hj := (box_mem ((d:ℤ),d) j.1.val (n-2*d)).mp j.1.prop
    change z ∈ square j.1.val d at hz
    simp [box_mem,domain,grid_le,abs_le] at hj hz ⊢
    omega
  have hc := card_le_univ (rim n d ∪ univ.map e)
  rw [card_union_of_disjoint hh,card_map,card_univ,Fintype.card_prod,Fintype.card_coe,
    box_size,show Fintype.card Channel = 7 by decide] at hc
  have ht : ((rim n d).card:ℝ)+(((n-2*d:ℕ):ℝ)+1)^2*7 ≤ Fintype.card (Index n) :=
    by exact_mod_cast hc
  rw [Nat.cast_sub hn,Nat.cast_mul,Nat.cast_ofNat,index_card] at ht
  unfold width
  nlinarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) d]

def border (n d : ℕ) := √(100*(d+1:ℝ)/width n)
lemma border_nn (n d : ℕ) : 0 ≤ border n d := sqrt_nonneg _
lemma border_limit (d : ℕ) : Tendsto (fun n => border n d) atTop (𝓝 0) := by
  have ht : Tendsto width atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa [border] using (tendsto_const_nhds (x := (100*(d+1:ℝ)))).div_atTop ht |>.sqrt

lemma rms_energy (X : Field n m) :
    avg (fun ω => ‖X ω‖^2) = ∑ i, avg (fun ω => X ω i ^ 2) := by
  simp_rw [EuclideanSpace.real_norm_sq_eq,avg_sum]

lemma rms_interior (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 2*d ≤ n)
    (hi : ∀ i : Index n, Deep d i.1 → avg (fun ω => X ω i ^ 2) ≤ a^2)
    (ho : ∀ i : Index n, ¬ Deep d i.1 → avg (fun ω => X ω i ^ 2) ≤ b^2) :
    rms X ≤ 6*a + border n d*b := by
  have hw := width_pos n
  have ht := border_nn n d
  rw [rms_le (by positivity),rms_energy]
  have hh (i : Index n) : avg (fun ω => X ω i ^ 2) ≤ a^2 + if ¬ Deep d i.1 then b^2 else 0 := by
    split
    next h => exact (ho _ h).trans (le_add_of_nonneg_left (sq_nonneg _))
    next h => rw [add_zero]; exact hi _ (not_not.mp h)
  apply (sum_le_sum (s := univ) fun i _ => hh i).trans
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_right (index_le n) (sq_nonneg a))
    (mul_le_mul_of_nonneg_right (rim_card n d hn) (sq_nonneg b))).trans
  rw [add_mul,add_sq,mul_pow (border n d*b),mul_pow (border n d),border,
    sq_sqrt (by positivity),show 100*(d+1:ℝ)/width n*b^2*width n^2 =
      100*(d+1:ℝ)*width n*b^2 by field_simp]
  unfold border at ht
  linarith only [mul_nonneg (show 0 ≤ 2*(6*a*width n) by positivity)
    (show 0 ≤ √(100*(d+1:ℝ)/width n)*b*width n by positivity)]

lemma rms_strip (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 2*d ≤ n)
    (hi : ∀ ω (i : Index n), Deep d i.1 → |X ω i| ≤ a)
    (ho : ∀ ω (i : Index n), ¬ Deep d i.1 → |X ω i| ≤ b) :
    rms X ≤ 6*a + border n d*b :=
  rms_interior ha hb hn (fun i h => avg_le fun ω =>
    sq_le_sq.mpr ((hi ω i h).trans (le_abs_self _))) fun i h => avg_le fun ω =>
    sq_le_sq.mpr ((ho ω i h).trans (le_abs_self _))

lemma eventually_border (d : ℕ) (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in bulk, 2*d ≤ s.2.1 ∧ border s.2.1 d*B ≤ ε := by
  have ht := (border_limit d).mul_const B
  rw [zero_mul] at ht
  exact eventually_n ((eventually_ge_atTop _).and ((ht.eventually_lt_const he).mono
    fun _ h => h.le))

def neighbors (n d : ℕ) (x : T) := (univ : Finset (Index n)).filter fun i => ρ x i.1 ≤ d
def volumeBound (d : ℕ) : ℝ := (2*(d:ℝ)+1)^2*7
lemma volume_pos (d : ℕ) : 0 < volumeBound d := by unfold volumeBound; positivity
lemma volume_le (n d : ℕ) (x : T) : ((neighbors n d x).card : ℝ) ≤ volumeBound d := by
  let f := fun i : Index n => (i.1.val,i.2)
  have hi : Function.Injective f := fun _ _ h =>
    Prod.ext (Subtype.ext (congrArg (fun j : T × Channel => j.1) h))
      (congrArg (fun j : T × Channel => j.2) h)
  have hs : (neighbors n d x).image f ⊆ square x d ×ˢ (univ : Finset Channel) := by
    rw [image_subset_iff]
    intro i h
    exact mem_product.mpr ⟨mem_square.mpr (mem_filter.mp h).2,mem_univ _⟩
  have ht := card_le_card hs
  rw [card_image_of_injective _ hi,card_product,card_square,card_univ,
    show Fintype.card Channel = 7 by decide] at ht
  unfold volumeBound; exact_mod_cast ht

def cut (S : Finset (Index n)) (X : Output n) : Output n :=
  WithLp.toLp 2 fun i => if i ∈ S then X i else 0
lemma cut_norm (S : Finset (Index n)) (X : Output n) : ‖cut S X‖^2 = ∑ i ∈ S, X i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [cut,ite_pow]
lemma stencil.cut_eq {F : Output n → Output n} (h : stencil d F) (i : Index n)
    (hi : Deep d i.1) (v : Output n) : F v i = F (cut (neighbors n d i.1) v) i := by
  apply h _ _ hi hi _ _ _ i.2
  intro z hz j
  have hm := domain_pad _ (hi.site hz)
  rw [sub_self,add_zero,filled v ⟨z,hm⟩,filled _ ⟨z,hm⟩]
  simp [cut,neighbors,hz]

lemma stencil.local_bound {F : Output n →ₗ[ℝ] Output n} (h : stencil d F) (i : Index n)
    (hi : Deep d i.1) (v : Output n) (ha : 0 ≤ a)
    (hv : ∀ j ∈ neighbors n d i.1, |v j| ≤ a) :
    |F v i| ≤ ‖row F i‖ * (√(volumeBound d)*a) := by
  rw [h.cut_eq _ hi,← row_eq]
  apply (abs_real_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [cut_norm,mul_pow,sq_sqrt (volume_pos d).le]
  apply (sum_le_sum fun j hj => sq_le_sq.mpr ((hv j hj).trans (le_abs_self _))).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (volume_le _ _ _) (sq_nonneg _)

end Melting.Fine.Scalar

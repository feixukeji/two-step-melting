import Melting.Upper.ObjectSum

/-! The two integrals of (smooth) with their common recentering factor.
The sign change in the integer lift converts the reference slip convention
to positive integer translates of the site gradient. -/
noncomputable section
open Orientation MeasureTheory Real Finset
namespace Melting.Upper

variable {Λ : Region} {κ K t C : ℝ} {n : ℕ} (hk : 1 ≤ κ) (hu : κ ≤ K)

def smoothed (Λ : Region) (κ t : ℝ) (n : ℕ) (Y : ↥(edges Λ) → V) (χ : Disp Λ → ℂ) :=
  ∫ z in cell Λ, χ z * ∫ i : Slip Λ, bare Λ κ t n (liftArray Y) (i,z) ∂Measure.count

lemma avg_lift (x : V) (n : ℕ) :
    average n (liftR x) = liftR ((n:ℝ)⁻¹ • x) := by
  ext <;> simp [average,liftR,Complex.real_smul]

lemma sharp_lift (x : V) :
    sharp (liftR x) = liftR ((4*x.1-2*x.2)/3,(4*x.2-2*x.1)/3) := by simp [sharp,liftR]

lemma adjoint_lift {E F : Type} [Fintype E] [Fintype F] (c : F → E → ℝ) (q : F → V) :
    ∃ x, adjoint c (tiltArray hk hu n (liftArray q)) = liftArray x := by
  let g := fun i => inverseMean hk ((n:ℝ)⁻¹ • q i)
  have he : tiltArray hk hu n (liftArray q) = liftArray g := by
    funext i
    change tilt hk hu (average n (liftR (q i))) = _
    rw [avg_lift,tilt_real]
    rfl
  let y := fun e => ∑ i, c i e • g i
  refine ⟨fun e => ((4*(y e).1-2*(y e).2)/3,(4*(y e).2-2*(y e).1)/3),?_⟩
  rw [he]
  funext e
  change sharp (incidence (fun e i => c i e) (liftArray g) e) = _
  rw [incidence_real]
  exact sharp_lift _

lemma scalar_pos {E F : Type} [Fintype E] [Fintype F] (hn : 0 < n)
    (c : F → E → ℝ) (t : ℝ) (q : F → V) :
    ∃ r : ℝ, 0 < r ∧ scalarFactor hk hu n t c (liftArray q) = (r:ℂ) := by
  let g := fun i => inverseMean hk ((n:ℝ)⁻¹ • q i)
  have ha (i : F) : amplitude hk hu n (liftR (q i)) = (amp κ (g i):ℂ) := by
    rw [amplitude,avg_lift,globalChart_real]
  have hl (i : F) : legendre hk hu n (liftR (q i)) =
      ((dot (g i) (q i)-n*ell κ (g i):ℝ):ℂ) := by
    rw [legendre,logMoment,avg_lift,globalChart_real,tilt_real]
    simp [g,bil,liftR,dot]
  obtain ⟨x,hx⟩ := adjoint_lift hk hu (n := n) c q
  refine ⟨(∏ i, amp κ (g i)/(n:ℝ)) *
      exp ((∑ i, -(dot (g i) (q i)-n*ell κ (g i))) -
        t/2*(∑ e, Orientation.sq (cart (x e)))),?_,?_⟩
  · exact mul_pos (prod_pos fun i _ =>
      div_pos ((ampMin_pos _).trans_le (amp_lower hk hu _)) (by positivity)) (exp_pos _)
  · unfold scalarFactor
    simp only [hx,liftArray,ha,hl,gram_real]
    push_cast
    rfl

lemma sample_link (i : Slip Λ) (z : Disp Λ) (e : ↥(edges Λ)) :
    sampleField Λ (-i,z) e = liftR (vec (i e)) + liftR (link z e) := by
  change liftR (edgeValue (fill Λ 0 (-i,z)) e) = _
  rw [← liftR_add]
  congr 1
  have he : (fill Λ 0 (-i,z)).1 = zeroExtend z := by funext x; rfl
  rw [edgeValue,he,link]
  have h : (fill Λ 0 (-i,z)).2 e = -(i e) := by simp [fill,e.prop]
  rw [h,show vec (-i e) = -vec (i e) by simp [vec]]
  abel

lemma sample_charge (i : Slip Λ) (z : Disp Λ) (f : ↥(faces Λ)) :
    sampleCurl Λ (-i,z) f = curl (extend (edges Λ) i) f := by
  have he : (fill Λ 0 (-i,z)).2 = -extend (edges Λ) i := by
    funext e; unfold extend fill; dsimp; split <;> simp
  change -circulation (fill Λ 0 (-i,z)).2 f = _
  rw [he,map_neg,Pi.neg_apply,neg_neg]
  rfl

def peakFactor (Λ : Region) (t : ℝ) := (peak t:ℂ) ^ (edges Λ).card

lemma heat_sample (ht : 0 < t) (i : Slip Λ) (z : Disp Λ) (X : Edge → V) :
    heat t (sampleField Λ (-i,z) - liftArray (fun e : ↥(edges Λ) => X e)) =
      peakFactor Λ t * allKernels t (noise z (liftArray X)) (edges Λ) i := by
  rw [heat,heatLog,Complex.exp_sum,allKernels,prod_subtype (edges Λ) (fun _ => Iff.rfl),
    peakFactor,← Fintype.card_coe,← card_univ,← prod_const,← prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  have he : (sampleField Λ (-i,z) - liftArray (fun a : ↥(edges Λ) => X a)) e =
      liftR (vec (i e))+noise z (liftArray X) e := by
    rw [Pi.sub_apply,sample_link,add_sub_assoc]; rfl
  have hp : (peak t:ℂ) ≠ 0 := by exact_mod_cast (peak_pos ht).ne'
  rw [he,kernel,mul_div_cancel₀ _ hp,extend,dite_eq_left e.prop]
  rfl

lemma real_center (H : Parameters K t C n) (Y : ↥(edges Λ) → V) :
    ∃ X : Edge → V, ∃ Q : ↥(faces Λ) → V,
      incidence (coeff Λ) (liftArray (fun e : ↥(edges Λ) => X e)) = liftArray Q ∧
      liftArray (fun e : ↥(edges Λ) => X e) = liftArray Y - (t:ℂ) •
        adjoint (coeff Λ) (tiltArray hk hu n (liftArray Q)) := by
  have hs := coarse_small Λ K H.ht H.hn H.width_ok H.row
  let a := fun f => ∑ e, coeff Λ f e • Y e
  obtain ⟨Q,hQ⟩ := hs.real_solution hk hu a
  obtain ⟨x,hx⟩ := adjoint_lift hk hu (n := n) (coeff Λ) Q
  let X := extend (edges Λ) (Y-t • x)
  have he : liftArray (fun e : ↥(edges Λ) => X e) = liftArray Y - (t:ℂ) •
      adjoint (coeff Λ) (tiltArray hk hu n (liftArray Q)) := by
    rw [hx]
    funext e
    simp [X,extend,e.prop,liftArray,liftR,Complex.real_smul]
  refine ⟨X,Q,?_,he⟩
  rw [he]
  exact recentered_curl hk hu _ _ _ _ (by rw [incidence_real]; exact hQ)

theorem smooth_factor (H : Parameters K t C n) (Y : ↥(edges Λ) → V) :
    ∃ X : Edge → V, ∃ r : ℝ, 0 < r ∧ ∀ χ : Disp Λ → ℂ,
      smoothed Λ κ t n Y χ = (r:ℂ) * residualIntegral Λ hk hu n t X χ := by
  obtain ⟨X,Q,hq,he⟩ := real_center hk hu H Y
  obtain ⟨r,hr,hs⟩ := scalar_pos hk hu H.hn (coeff Λ) t Q
  have hq' (f : ↥(faces Λ)) : liftArray Q f = faceArg Λ (liftArray X) f := by
    have ho (e) (h : e ∉ edges Λ) : truncate (edges Λ) (liftArray X) e = 0 := by simp [truncate,h]
    have h := incidence_curl Λ _ ho
    have hr' : (fun e : ↥(edges Λ) => truncate (edges Λ) (liftArray X) e) =
        liftArray (fun e : ↥(edges Λ) => X e) := by
      funext e; simp [truncate,e.prop,liftArray]
    rw [hr',hq] at h
    exact congrFun h f
  have hp := peak_pos H.ht
  refine ⟨X,r*peak t^(edges Λ).card,by positivity,fun χ => ?_⟩
  have hi (i : Slip Λ) (z : Disp Λ) :
      bare Λ κ t n (liftArray Y) (-i,z) =
        ((r*peak t^(edges Λ).card:ℝ):ℂ) * residualWeight hk hu n t X z i := by
    have h := factor hk hu H.hn H.ht (coeff Λ) _ _ _ _ _ (tube_real Q _ _) hq
      (sample_incidence Λ (-i,z)) he
    rw [bare_eq,h,hs,heat_sample H.ht,residualWeight,prod_subtype (faces Λ) (fun _ => Iff.rfl)]
    simp only [sample_charge,hq',peakFactor,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  rw [smoothed,residualIntegral,← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  dsimp only
  rw [← integral_neg_eq_self (fun i => bare Λ κ t n (liftArray Y) (i,z))]
  simp_rw [hi,integral_const_mul]
  rw [mul_left_comm]

end Melting.Upper

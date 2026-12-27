import Melting.FiberMeasure

noncomputable section
open Orientation Finset Real
namespace Melting.Hot

variable {Λ : Region} {K : ℝ}

def pairInput (z : Draw Λ) : Ensemble Λ := (embedInts Λ z.1, bindSites (z.2,0))
def stateD (z : Draw Λ) := draw Λ 0 (transport Λ z)
def fieldD (z : Draw Λ) := Y Λ (pairInput z)

def castT (u : T) : V := (u.1,u.2)
def castQ (q : Charges Λ) (i : ↥(faces Λ)) := castT (q i)

lemma gamma_undo (u : V) : unGamma (gamma u) = u := by
  have hr : (√3 : ℝ) ≠ 0 := by positivity
  ext <;> simp [unGamma,gamma] <;> field_simp <;> ring

lemma extend_pair (u : Disp Λ) (t : Times Λ) (x : T) :
    zeroExtend (bindSites (u,t)) x = (zeroExtend u x,zeroExtend t x) := by
  unfold zeroExtend; split <;> rfl

lemma pair_disp (z : Draw Λ) (x : T) : u (stateD z).1 x = gamma (zeroExtend z.2 x) := by
  by_cases hx : x ∈ Λ <;> ext <;>
    simp [stateD,transport,draw,fill,u,cart,rotateD,gamma,zeroExtend,hx] <;> ring

lemma pair_slip (z : Draw Λ) (e : ↥(edges Λ)) :
    (stateD z).1.2 e = -R (z.1.1 e) := by
  simp [stateD,transport,draw,fill,rotateInt,e.property]

lemma fieldD_B (z : Draw Λ) : realBonds Λ (fieldD z) = B (stateD z).1 := by
  have ha (v t : V) : gamma (v+t) = gamma v + gamma t := by ext <;> simp [gamma] <;> ring
  funext e
  by_cases he : e ∈ edges Λ
  · let i : ↥(edges Λ) := ⟨e,he⟩
    have hh : (realExtend Λ (fieldD z) e).1 =
        castT (z.1.1 i) + (zeroExtend z.2 (head e) - zeroExtend z.2 (tail e)) := by
      simp [realExtend,fieldD,Y,pairInput,injectModes,embedInts,castLabel,castT,he,i,link,
        siteLink,extend_pair,show ∀ x, zeroExtend (0 : Times Λ) x = 0 by intro x; simp [zeroExtend]]
    change gamma (realExtend Λ (fieldD z) e).1 = B _ _
    rw [hh,ha,gamma_sub,show gamma (castT (z.1.1 i)) = lat (R (z.1.1 i)) from gamma_cast _,
      B,d,pair_disp,pair_disp,show (stateD z).1.2 e = _ from pair_slip z i]
    rw [show lat (-R (z.1.1 i)) = -lat (R (z.1.1 i)) by simpa using lat_sub 0 (R (z.1.1 i))]
    abel
  · rw [realBonds_out (fieldD z) e he]
    exact (inactive_B (forgetTurns Λ (transport Λ z)) e he).symm

lemma fieldD_S (z : Draw Λ) :
    realTurns Λ (fieldD z) = fun e => ((stateD z).2 e : ℝ) := by
  funext e
  by_cases he : e ∈ edges Λ
  · simp [stateD,realTurns,realExtend,fieldD,Y,pairInput,injectModes,embedInts,castLabel,
      he,link,siteLink,extend_pair,draw,transport,rotateInt,
      show ∀ x, zeroExtend (0 : Times Λ) x = 0 by intro x; simp [zeroExtend]]
  · have hf : e ∉ free Λ := by simp [free,he]
    rw [realTurns_out _ e he]; simp [stateD,draw,he,hf]

lemma charge_id (z : Draw Λ) (f : Face) :
    Q (stateD z) f = R (qmap (cochain Λ (embedInts Λ z.1)) f) := by
  let v := toConfig (cochain Λ (embedInts Λ z.1))
  have hs : (stateD z).2 = v.2 := by
    funext e
    by_cases he : e ∈ edges Λ
    · simp [stateD,draw,transport,rotateInt,v,toConfig,cochain,spread,he,embedInts]
    · have hf : e ∉ free Λ := by simp [free,he]
      simp [stateD,draw,he,hf,v,toConfig,cochain,spread]
  have hu : (stateD z).1.2 = v.1.2 := by
    funext e
    by_cases he : e ∈ edges Λ
    · simp [stateD,draw,transport,rotateInt,fill,v,toConfig,cochain,spread,he,embedInts,
        show ∀ t, R (-t) = -R t by intro t; ext <;> simp [R] <;> ring]
    · simp [stateD,draw,fill,he,v,toConfig,cochain,spread,R]; rfl
  have hh : Q (stateD z) f = Q v f := by simp only [Q,burgers,c,hu,hs]
  exact hh.trans (Q_toConfig _ _)

lemma kernel_iff (z : Draw Λ) :
    costQ (transport Λ z) = 0 ↔ qIndex Λ (embedInts Λ z.1) = 0 := by
  rw [mask_iff]
  change (∀ f ∈ faces Λ, Q (stateD z) f = 0) ↔ _
  simp_rw [charge_id]
  constructor
  · intro h; funext i
    apply rot_injective
    rw [Pi.zero_apply,map_zero]
    exact h _ i.property
  · intro h f hf
    have hh : qmap (cochain Λ (embedInts Λ z.1)) f = 0 := congrFun h ⟨f,hf⟩
    rw [hh]; exact rot.map_zero

lemma fieldD_charge (z : Draw Λ) :
    realCharge Λ (fieldD z) = castQ (qIndex Λ (embedInts Λ z.1)) := by
  funext i
  change unGamma (localQ (realBonds Λ (fieldD z)) (realTurns Λ (fieldD z)) i) = _
  rw [fieldD_B,fieldD_S,localQ_eq,charge_id,← gamma_cast,gamma_undo]
  rfl

lemma zero_charge (z : KSpace Λ) : realCharge Λ (fieldD (forgetKernel z)) = 0 := by
  rw [fieldD_charge,show (forgetKernel z).1 = z.1.val from rfl,z.1.property]
  funext i; simp [castQ,castT]

lemma lift_cast (z : Field) (h : Active Λ z) :
    realCharge Λ (injectModes Λ (pack Λ z)) = castQ (qBox Λ z) := by
  have he (e) : realExtend Λ (injectModes Λ (pack Λ z)) e = locField z e := by
    by_cases he : e ∈ edges Λ
    · simp [realExtend,injectModes,pack,he,locField]
    · simp [realExtend,he,locField,castLabel,(h _ he).1,(h _ he).2]; rfl
  have hb : realBonds Λ (injectModes Λ (pack Λ z)) = B (toConfig z).1 := by
    funext e; change gamma (realExtend Λ _ e).1 = _
    rw [he,locField,castLabel,gamma_cast]
    simp [B,d,u,toConfig,cart,show ∀ t, R (-t) = -R t by intro t; ext <;> simp [R] <;> ring,
      show ∀ t, lat (-t) = -lat t by intro t; simpa using lat_sub 0 t]
  have hs : realTurns Λ (injectModes Λ (pack Λ z)) = fun e => ((toConfig z).2 e : ℝ) := by
    funext e; change (realExtend Λ _ e).2 = _; rw [he]; rfl
  funext i
  change unGamma (localQ (realBonds Λ _) (realTurns Λ _) i) = _
  rw [hb,hs,localQ_eq,Q_toConfig,← gamma_cast,gamma_undo]; rfl

end Melting.Hot

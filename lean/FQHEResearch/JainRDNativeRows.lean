import FQHEResearch.JainRDFluxInvariant

open scoped BigOperators
namespace FQHEResearch.JainRDNativeRows
open FQHEResearch.JainRDFluxInvariant
open FQHEResearch.JainMixedWeightModel
open FQHEResearch.JainTargetTransportActual
open FQHEResearch.JainTargetTransferModel
open FQHEResearch.JainElectronicChoiceChain
open FQHEResearch.JainElectronicNativeTransfer
open FQHEResearch.JainElectronicEndpointContraction
open FQHEResearch.JainElectronicSequentialSweep
open FQHEResearch.JainElectronicNativeRows
open FQHEResearch.JainElectronicNativeNormalization
open FQHEResearch.JainLocalTransfer

noncomputable def rdLocalWeight (q : ℕ) (s : Bool) (a : LocalChoice q) : ℝ :=
  if s then targetLocalWeight q true a+3*targetLocalWeight q false a
  else targetLocalWeight q false a

noncomputable def rdWeight (q : ℝ) (s : Bool) (F : ℝ→ℝ) : ℝ :=
  if s then dWeight q F else F 0

theorem rdLocalWeight_sum (q : ℕ) (hq : 0<q) (s : Bool) (F : ℝ→ℝ) :
    (∑ a : LocalChoice q,rdLocalWeight q s a*F (coord q a))=rdWeight (q:ℝ) s F := by
  cases s
  · simp only [rdLocalWeight,rdWeight,Bool.false_eq_true,if_false]
    rw [targetLocalWeight_sum q hq]
    rfl
  · simp only [rdLocalWeight,rdWeight,if_pos rfl,if_true,add_mul,mul_assoc,Finset.sum_add_distrib]
    rw [← Finset.mul_sum,targetLocalWeight_sum q hq true F,targetLocalWeight_sum q hq false F]
    simp [rsWeight] <;> ring

/-- Row multiplication by the original MR or MD=MS+3MR. -/
noncomputable def rdRowStep (x : ℝ) (s : Bool) (z : ℝ×ℝ) : ℝ×ℝ :=
  if s then (z.1*(-2-x)-z.2*x,z.1*x+z.2*(x-2)) else (z.1,0)

theorem rdStep_affine (q : ℝ) (hq : q≠0) (s : Bool) (z : ℝ×ℝ) :
    (fun v=>rdWeight q s (fun u=>rowFn z u*(1+u+v)))=
      rowFn (rdRowStep (parameter q) s z) := by
  funext v
  cases s with
  | false =>
    simp only [rdWeight,rdRowStep,Bool.false_eq_true,if_false,rowFn]
    ring
  | true =>
    simp only [rdWeight,rdRowStep,if_pos rfl,if_true,dWeight,rowFn,parameter]
    field_simp [hq] <;> ring

noncomputable def rdRowProduct (x : ℝ) :
    (n : ℕ) → (Fin n→Bool) → (ℝ×ℝ) → (ℝ×ℝ)
  | 0,_,z => z
  | n+1,w,z => rdRowProduct x n (fun i=>w i.succ) (rdRowStep x (w 0) z)

theorem rd_indexedSweep_rows (q : ℕ) (hq : 0<q) (n : ℕ)
    (w : Fin n→Bool) (z : ℝ×ℝ) (v : ℝ) :
    indexedSweep (coord q) n (fun j=>rdLocalWeight q (w j)) (rowFn z) v =
      rowFn (rdRowProduct (parameter (q:ℝ)) n w z) v := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [indexedSweep,rdRowProduct]
    have he : (fun y=>∑ b : LocalChoice q,rdLocalWeight q (w 0) b*
        rowFn z (coord q b)*(1+coord q b+y)) =
        rowFn (rdRowStep (parameter (q:ℝ)) (w 0) z) := by
      funext y
      have hfun : (∑ b : LocalChoice q,rdLocalWeight q (w 0) b*
          rowFn z (coord q b)*(1+coord q b+y)) =
          ∑ b : LocalChoice q,rdLocalWeight q (w 0) b*
            (rowFn z (coord q b)*(1+coord q b+y)) := by
        apply Finset.sum_congr rfl
        intro b _
        ring
      rw [hfun,rdLocalWeight_sum q hq (w 0) (fun u=>rowFn z u*(1+u+y))]
      have hqR : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
      exact congrFun (rdStep_affine (q:ℝ) hqR (w 0) z) y
    rw [he,ih]

theorem rdInvariant_endpoints (k q : ℕ) (w : Fin (k+2)→Bool) :
    rdInvariantWeight q (active k) w 0=signedLocalWeight q true ∧
    rdInvariantWeight q (active k) w (Fin.last (k+1))=signedLocalWeight q true := by
  constructor <;> funext a <;> simp [rdInvariantWeight,active]

theorem rdInvariant_interior (k q : ℕ) (w : Fin (k+2)→Bool)
    (i : Fin k) :
    rdInvariantWeight q (active k) w (Fin.castSucc i.succ)=
      rdLocalWeight q (internalWord w i) := by
  have hi := i.isLt
  have ha : active k (Fin.castSucc i.succ)=true := by simp [active]
  funext a
  unfold internalWord
  cases h : w (Fin.castSucc i.succ) <;>
    simp [rdInvariantWeight,rdLocalWeight,targetLocalWeight,ha,h] <;> ring

/-- Exact full finite R/D chain using previously accepted full
product sweep and physical left/right endpoint contractions. -/
theorem rd_full_chain_rows (k q : ℕ) (hq : 0<q) (w : Fin (k+2)→Bool) :
    weightedSum (rdInvariantWeight q (active k) w) (chainKernel k q)=
      -(q:ℝ)*
        ((rdRowProduct (parameter (q:ℝ)) k (internalWord w) (leftRow q)).1*parameter (q:ℝ)+
         (rdRowProduct (parameter (q:ℝ)) k (internalWord w) (leftRow q)).2*(parameter (q:ℝ)-2)) := by
  unfold weightedSum
  rw [generic_full_choice_sweep]
  obtain ⟨hL,hR⟩ := rdInvariant_endpoints k q w
  have hInit : (fun y=>∑ b : LocalChoice q,
      signedLocalWeight q true b*((q:ℝ)*coord q b)*(1+coord q b+y))=rowFn (leftRow q) := by
    funext y
    have hfun : (∑ b : LocalChoice q,signedLocalWeight q true b*((q:ℝ)*coord q b)*(1+coord q b+y))=
        ∑ b : LocalChoice q,signedLocalWeight q true b*((q:ℝ)*coord q b*(1+coord q b+y)) := by
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [hfun,nativeEndpoint q hq]
    unfold leftRow rowFn
    ring
  have hs (v : ℝ) :
      indexedSweep (coord q) (k+1) (fun j=>rdInvariantWeight q (active k) w (Fin.castSucc j))
        (fun u=>(q:ℝ)*u) v =
      rowFn (rdRowProduct (parameter (q:ℝ)) k (internalWord w) (leftRow q)) v := by
    simp only [indexedSweep]
    have h0 : (Fin.castSucc (0 : Fin (k+1)) : Fin (k+2))=0 := Fin.ext rfl
    rw [h0,hL,hInit]
    simp_rw [rdInvariant_interior]
    exact rd_indexedSweep_rows q hq k (internalWord w) (leftRow q) v
  simp_rw [hR,hs]
  have he :
      (∑ b : LocalChoice q,signedLocalWeight q true b*((q:ℝ)*coord q b)*
        rowFn (rdRowProduct (parameter (q:ℝ)) k (internalWord w) (leftRow q)) (coord q b)) =
      ∑ b : LocalChoice q,signedLocalWeight q true b*
        ((q:ℝ)*coord q b*rowFn (rdRowProduct (parameter (q:ℝ)) k (internalWord w) (leftRow q)) (coord q b)) := by
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [he,rightEndpoint_row q hq]

end FQHEResearch.JainRDNativeRows

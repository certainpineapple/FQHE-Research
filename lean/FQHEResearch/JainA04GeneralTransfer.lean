import FQHEResearch.JainTargetTransferModel
import FQHEResearch.JainAnyTargetActual

open scoped BigOperators
namespace FQHEResearch.JainA04GeneralTransfer
open JainMixedWeightModel JainElectronicChoiceChain JainElectronicNativeTransfer
open JainElectronicEndpointContraction JainElectronicSequentialSweep JainElectronicLocalAggregation
open JainElectronicNativeRows JainLocalTransfer JainPairPrefix JainTargetTransferModel
open JainTargetTransportActual

noncomputable def targetLocalWeightP (p q : ℕ) (s : Bool) (a : LocalChoice q) : ℝ :=
  signedLocalWeight q s a+
    (if s then ((q : ℝ)-(p : ℝ))*signedLocalWeight q false a else 0)

noncomputable def rsWeightP (p q : ℝ) (s : Bool) (f : ℝ → ℝ) : ℝ :=
  match s with
  | false => f 0
  | true => dWeight q f-(p+1)*f 0

theorem targetLocalWeightP_sum (p q : ℕ) (hq : 0<q) (s : Bool) (F : ℝ → ℝ) :
    (∑ a : LocalChoice q,targetLocalWeightP p q s a*F (coord q a))=
      rsWeightP (p : ℝ) (q : ℝ) s F := by
  cases s
  · simp only [targetLocalWeightP,Bool.false_eq_true,if_false,add_zero]
    rw [signedLocalWeight_sum,localAggregate_marked q hq]
    simp [rsWeightP,markedPairBlock_R]
  · simp only [targetLocalWeightP,if_pos rfl,if_true,add_mul,Finset.sum_add_distrib,mul_assoc]
    rw [← Finset.mul_sum,signedLocalWeight_sum q true F,signedLocalWeight_sum q false F,
      localAggregate_marked q hq true F,localAggregate_marked q hq false F]
    simp only [if_pos rfl, Bool.false_eq_true, if_false, if_true]
    have hD := markedPairBlock_D q hq F
    rw [markedPairBlock_R] at hD ⊢
    unfold rsWeightP
    rw [← hD]
    ring

noncomputable def rsRowStepP (p x : ℝ) (s : Bool) (z : ℝ×ℝ) : ℝ×ℝ :=
  match s with
  | false => (z.1,0)
  | true => (z.1*(-p-3-x)-z.2*x,z.1*x+z.2*(x-2))

theorem rsStep_affineP (p q : ℝ) (hq : q≠0) (s : Bool) (z : ℝ×ℝ) :
    (fun v=>rsWeightP p q s (fun u=>rowFn z u*(1+u+v)))=
      rowFn (rsRowStepP p (parameter q) s z) := by
  funext v
  cases s <;> simp only [rsWeightP,dWeight,rowFn,rsRowStepP,parameter] <;>
    field_simp [hq] <;> ring

noncomputable def targetRowProductP (p x : ℝ) :
    (n : ℕ) → (Fin n → Bool) → (ℝ×ℝ) → (ℝ×ℝ)
  | 0,_,z => z
  | n+1,s,z => targetRowProductP p x n (fun i => s i.succ) (rsRowStepP p x (s 0) z)

/-- Target sequential contraction with the exact updated local
weights is the original matrix row product. -/
theorem target_indexedSweep_rowsP (p q : ℕ) (hq : 0<q) (n : ℕ)
    (s : Fin n → Bool) (z : ℝ×ℝ) (v : ℝ) :
    indexedSweep (coord q) n (fun j => targetLocalWeightP p q (s j)) (rowFn z) v=
      rowFn (targetRowProductP (p : ℝ) (parameter (q : ℝ)) n s z) v := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [indexedSweep,targetRowProductP]
    have he : (fun y => ∑ b : LocalChoice q,
        targetLocalWeightP p q (s 0) b*rowFn z (coord q b)*(1+coord q b+y)) =
        rowFn (rsRowStepP (p : ℝ) (parameter (q : ℝ)) (s 0) z) := by
      funext y
      have hfun : (∑ b : LocalChoice q,targetLocalWeightP p q (s 0) b*
        rowFn z (coord q b)*(1+coord q b+y)) =
          ∑ b : LocalChoice q,targetLocalWeightP p q (s 0) b*
            (rowFn z (coord q b)*(1+coord q b+y)) := by
        apply Finset.sum_congr rfl
        intro b _
        ring
      rw [hfun,targetLocalWeightP_sum p q hq (s 0) (fun u => rowFn z u*(1+u+y))]
      have hqR : (q : ℝ)≠0 := by exact_mod_cast hq.ne'
      exact congrFun (rsStep_affineP (p : ℝ) (q : ℝ) hqR (s 0) z) y
    rw [he,ih]

/-- Original arbitrary p uses native S-type physical endpoints and updated
target weights on all internal positions. -/
noncomputable def targetFullWeightP (k p q : ℕ) (s : Fin k → Bool) :
    Fin (k+2) → LocalChoice q → ℝ :=
  fun i => if h0 : i.val=0 then signedLocalWeight q true
    else if hN : i.val=k+1 then signedLocalWeight q true
    else targetLocalWeightP p q (s ⟨i.val-1,by have hi:=i.isLt; omega⟩)

/-- Exact arbitrary-p full finite chain transfer for arbitrary
internal word. Endpoint signs and q factors retained. -/
theorem target_full_chain_rowsP (k p q : ℕ) (hq : 0<q) (s : Fin k → Bool) :
    (∑ a : Fin (k+2) → LocalChoice q,
      (∏ j,targetFullWeightP k p q s j (a j))*chainKernel k q a)=
      -(q : ℝ)*
        ((targetRowProductP (p : ℝ) (parameter (q : ℝ)) k s (leftRow q)).1*parameter (q : ℝ)+
         (targetRowProductP (p : ℝ) (parameter (q : ℝ)) k s (leftRow q)).2*(parameter (q : ℝ)-2)) := by
  rw [generic_full_choice_sweep]
  have hL : targetFullWeightP k p q s 0=signedLocalWeight q true := by simp [targetFullWeightP]
  have hR : targetFullWeightP k p q s (Fin.last (k+1))=signedLocalWeight q true := by
    simp [targetFullWeightP]
  have hI (i : Fin k) : targetFullWeightP k p q s (Fin.castSucc i.succ)=targetLocalWeightP p q (s i) := by
    have hi := i.isLt
    have h0 : (Fin.castSucc i.succ : Fin (k+2)).val≠0 := by simp
    have hN : (Fin.castSucc i.succ : Fin (k+2)).val≠k+1 := by simp <;> omega
    simp only [targetFullWeightP,dif_neg h0,dif_neg hN]
    congr 1
  have hInit : (fun y => ∑ b : LocalChoice q,
      signedLocalWeight q true b*((q : ℝ)*coord q b)*(1+coord q b+y))=rowFn (leftRow q) := by
    funext y
    have hfun : (∑ b : LocalChoice q,signedLocalWeight q true b*((q : ℝ)*coord q b)*(1+coord q b+y))=
        ∑ b : LocalChoice q,signedLocalWeight q true b*((q : ℝ)*coord q b*(1+coord q b+y)) := by
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [hfun,nativeEndpoint q hq]
    unfold leftRow rowFn
    ring
  have hs (v : ℝ) :
      indexedSweep (coord q) (k+1) (fun j => targetFullWeightP k p q s (Fin.castSucc j))
        (fun u => (q : ℝ)*u) v =
      rowFn (targetRowProductP (p : ℝ) (parameter (q : ℝ)) k s (leftRow q)) v := by
    simp only [indexedSweep]
    have h0 : (Fin.castSucc (0 : Fin (k+1)) : Fin (k+2))=0 := Fin.ext rfl
    rw [h0,hL,hInit]
    simp_rw [hI]
    exact target_indexedSweep_rowsP p q hq k s (leftRow q) v
  simp_rw [hR,hs]
  have he :
      (∑ b : LocalChoice q,signedLocalWeight q true b*((q : ℝ)*coord q b)*
        rowFn (targetRowProductP (p : ℝ) (parameter (q : ℝ)) k s (leftRow q)) (coord q b)) =
      ∑ b : LocalChoice q,signedLocalWeight q true b*
        ((q : ℝ)*coord q b*rowFn (targetRowProductP (p : ℝ) (parameter (q : ℝ)) k s (leftRow q)) (coord q b)) := by
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [he,rightEndpoint_row q hq]

theorem targetModel_eqP (k p q : ℕ) (hp : 0<p) (hq : 0<q) (s : Fin (k+2) → Bool) :
    mixedModel q (active k) (chainKernel k q) (fun _ => p-1) s =
      ∑ a : Fin (k+2) → LocalChoice q,
        (∏ j,targetFullWeightP k p q (internalWord s) j (a j))*chainKernel k q a := by
  unfold mixedModel weightedSum
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hi := i.isLt
  by_cases h0 : i.val=0
  · simp [mixedWeight,active,targetFullWeightP,h0]
  by_cases hN : i.val=k+1
  · simp [mixedWeight,active,targetFullWeightP,h0,hN]
  have hpidx : 0 < i.val := by omega
  have hlt : i.val < k+1 := by omega
  have ha : active k i=true := by simp [active,hpidx,hlt]
  have he : Fin.castSucc (⟨i.val-1,by omega⟩ : Fin k).succ=i := by
    apply Fin.ext
    change i.val-1+1=i.val
    omega
  have he' : (⟨1+(i.val-1),by omega⟩ : Fin (k+2)) = i := by apply Fin.ext; dsimp; omega
  have hq1 : 1≤q := hq
  have hs : internalWord s (⟨i.val-1,by omega⟩ : Fin k)=s i := by
    unfold internalWord
    exact congrArg s he
  simp only [mixedWeight,ha,if_true,targetFullWeightP,dif_neg h0,dif_neg hN,hs,targetLocalWeightP,Nat.cast_sub hq1,Nat.cast_sub hp,Nat.cast_one] <;> ring

end FQHEResearch.JainA04GeneralTransfer

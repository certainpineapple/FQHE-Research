import FQHEResearch.JainMixedWeightModel
import FQHEResearch.JainElectronicNativeRows

open scoped BigOperators
namespace FQHEResearch.JainTargetTransferModel
open FQHEResearch.JainMixedWeightModel
open FQHEResearch.JainElectronicChoiceChain
open FQHEResearch.JainElectronicNativeTransfer
open FQHEResearch.JainElectronicEndpointContraction
open FQHEResearch.JainElectronicSequentialSweep
open FQHEResearch.JainElectronicLocalAggregation
open FQHEResearch.JainElectronicNativeRows
open FQHEResearch.JainLocalTransfer
open FQHEResearch.JainPairPrefix

noncomputable def targetLocalWeight (q : ℕ) (s : Bool) (a : LocalChoice q) : ℝ :=
  signedLocalWeight q s a+
    (if s then ((q : ℝ)-2)*signedLocalWeight q false a else 0)

/-- Exact target p=2 local update of the signed native choices
contracts to the actual paper's target rsWeight. -/
theorem targetLocalWeight_sum (q : ℕ) (hq : 0<q) (s : Bool) (F : ℝ → ℝ) :
    (∑ a : LocalChoice q,targetLocalWeight q s a*F (coord q a))=
      rsWeight (q : ℝ) s F := by
  cases s
  · simp only [targetLocalWeight,Bool.false_eq_true,if_false,add_zero]
    rw [signedLocalWeight_sum,localAggregate_marked q hq]
    simp [rsWeight,markedPairBlock_R]
  · simp only [targetLocalWeight,if_pos rfl,if_true,add_mul,Finset.sum_add_distrib,mul_assoc]
    rw [← Finset.mul_sum,signedLocalWeight_sum q true F,signedLocalWeight_sum q false F,localAggregate_marked q hq true F,localAggregate_marked q hq false F]
    exact targetWeight_two q hq true F

/-- Generic complete physical chain product, with arbitrary local
weight at every position, split off the right endpoint. -/
theorem generic_choice_path (k q : ℕ) (W : Fin (k+2) → LocalChoice q → ℝ)
    (a : Fin (k+1) → LocalChoice q) (b : LocalChoice q) :
    (∏ j,W j (snocA a b j))*chainKernel k q (snocA a b)=
      W (Fin.last (k+1)) b*((q : ℝ)*coord q b)*
        pathTerm (coord q) (k+1) (fun j => W (Fin.castSucc j)) a
          (fun u => (q : ℝ)*u) (coord q b) := by
  rw [Fin.prod_univ_castSucc,pathTerm_product]
  unfold chainKernel
  have hz : (0 : Fin (k+2))=Fin.castSucc (0 : Fin (k+1)) := Fin.ext rfl
  rw [hz,snocA_castSucc,snocA_last]
  simp_rw [snocA_castSucc,snoc_nextCoord]
  ring

theorem generic_full_choice_sweep (k q : ℕ) (W : Fin (k+2) → LocalChoice q → ℝ) :
    (∑ a : Fin (k+2) → LocalChoice q,
      (∏ j,W j (a j))*chainKernel k q a)=
      ∑ b : LocalChoice q,W (Fin.last (k+1)) b*((q : ℝ)*coord q b)*
        indexedSweep (coord q) (k+1) (fun j => W (Fin.castSucc j))
          (fun u => (q : ℝ)*u) (coord q b) := by
  classical
  rw [← (lastTailEquiv (A:=LocalChoice q) (k+1)).sum_comp,Fintype.sum_prod_type]
  simp only [lastTailEquiv,Equiv.coe_fn_mk]
  simp_rw [generic_choice_path]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.mul_sum,exact_finite_sequential_sweep]

noncomputable def targetRowProduct (x : ℝ) :
    (n : ℕ) → (Fin n → Bool) → (ℝ×ℝ) → (ℝ×ℝ)
  | 0,_,z => z
  | n+1,s,z => targetRowProduct x n (fun i => s i.succ) (rsRowStep x (s 0) z)

/-- Target sequential contraction with the exact updated local
weights is the original matrix row product. -/
theorem target_indexedSweep_rows (q : ℕ) (hq : 0<q) (n : ℕ)
    (s : Fin n → Bool) (z : ℝ×ℝ) (v : ℝ) :
    indexedSweep (coord q) n (fun j => targetLocalWeight q (s j)) (rowFn z) v=
      rowFn (targetRowProduct (parameter (q : ℝ)) n s z) v := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [indexedSweep,targetRowProduct]
    have he : (fun y => ∑ b : LocalChoice q,
        targetLocalWeight q (s 0) b*rowFn z (coord q b)*(1+coord q b+y)) =
        rowFn (rsRowStep (parameter (q : ℝ)) (s 0) z) := by
      funext y
      have hfun : (∑ b : LocalChoice q,targetLocalWeight q (s 0) b*
        rowFn z (coord q b)*(1+coord q b+y)) =
          ∑ b : LocalChoice q,targetLocalWeight q (s 0) b*
            (rowFn z (coord q b)*(1+coord q b+y)) := by
        apply Finset.sum_congr rfl
        intro b _
        ring
      rw [hfun,targetLocalWeight_sum q hq (s 0) (fun u => rowFn z u*(1+u+y))]
      have hqR : (q : ℝ)≠0 := by exact_mod_cast hq.ne'
      exact congrFun (rsStep_affine (q : ℝ) hqR (s 0) z) y
    rw [he,ih]

/-- Original p=2 uses native S-type physical endpoints and updated
target weights on all internal positions. -/
noncomputable def targetFullWeight (k q : ℕ) (s : Fin k → Bool) :
    Fin (k+2) → LocalChoice q → ℝ :=
  fun i => if h0 : i.val=0 then signedLocalWeight q true
    else if hN : i.val=k+1 then signedLocalWeight q true
    else targetLocalWeight q (s ⟨i.val-1,by have hi:=i.isLt; omega⟩)

/-- Exact target p=2 full finite chain transfer for arbitrary
internal word. Endpoint signs and q factors retained. -/
theorem target_full_chain_rows (k q : ℕ) (hq : 0<q) (s : Fin k → Bool) :
    (∑ a : Fin (k+2) → LocalChoice q,
      (∏ j,targetFullWeight k q s j (a j))*chainKernel k q a)=
      -(q : ℝ)*
        ((targetRowProduct (parameter (q : ℝ)) k s (leftRow q)).1*parameter (q : ℝ)+
         (targetRowProduct (parameter (q : ℝ)) k s (leftRow q)).2*(parameter (q : ℝ)-2)) := by
  rw [generic_full_choice_sweep]
  have hL : targetFullWeight k q s 0=signedLocalWeight q true := by simp [targetFullWeight]
  have hR : targetFullWeight k q s (Fin.last (k+1))=signedLocalWeight q true := by
    simp [targetFullWeight]
  have hI (i : Fin k) : targetFullWeight k q s (Fin.castSucc i.succ)=targetLocalWeight q (s i) := by
    have hi := i.isLt
    have h0 : (Fin.castSucc i.succ : Fin (k+2)).val≠0 := by simp
    have hN : (Fin.castSucc i.succ : Fin (k+2)).val≠k+1 := by simp <;> omega
    simp only [targetFullWeight,dif_neg h0,dif_neg hN]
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
      indexedSweep (coord q) (k+1) (fun j => targetFullWeight k q s (Fin.castSucc j))
        (fun u => (q : ℝ)*u) v =
      rowFn (targetRowProduct (parameter (q : ℝ)) k s (leftRow q)) v := by
    simp only [indexedSweep]
    have h0 : (Fin.castSucc (0 : Fin (k+1)) : Fin (k+2))=0 := Fin.ext rfl
    rw [h0,hL,hInit]
    simp_rw [hI]
    exact target_indexedSweep_rows q hq k s (leftRow q) v
  simp_rw [hR,hs]
  have he :
      (∑ b : LocalChoice q,signedLocalWeight q true b*((q : ℝ)*coord q b)*
        rowFn (targetRowProduct (parameter (q : ℝ)) k s (leftRow q)) (coord q b)) =
      ∑ b : LocalChoice q,signedLocalWeight q true b*
        ((q : ℝ)*coord q b*rowFn (targetRowProduct (parameter (q : ℝ)) k s (leftRow q)) (coord q b)) := by
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [he,rightEndpoint_row q hq]

end FQHEResearch.JainTargetTransferModel

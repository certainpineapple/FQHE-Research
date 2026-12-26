import FQHEResearch.JainMixedPairOffsets
import FQHEResearch.JainTargetTransferModel

open scoped BigOperators
namespace FQHEResearch.JainTargetTransportActual
open FQHEResearch.JainMixedPairOffsets
open FQHEResearch.JainMixedWeightModel
open FQHEResearch.JainTargetTransferModel
open FQHEResearch.JainWordUpdateTransport
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainPairActualRemultiply
open FQHEResearch.JainElectronicChoiceChain
open FQHEResearch.JainElectronicFullChoice
open FQHEResearch.JainElectronicRequestedWord
open FQHEResearch.JainElectronicNativeTransfer
open FQHEResearch.JainElectronicNativeRows
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainLocalTransfer

def active (k : ℕ) (i : Fin (k+2)) : Bool :=
  decide (0 < i.val ∧ i.val < k+1)

def physicalWord {k : ℕ} (s : Fin (k+2) → Bool) (i : Fin (k+2)) : Bool :=
  if active k i then s i else true

/-- Native offset q−1 makes mixed local correction exactly zero.
Inactive endpoints have original S-type physical support. -/
theorem nativeModel_eq (k q : ℕ) (s : Fin (k+2) → Bool) :
    mixedModel q (active k) (chainKernel k q) (fun _ => q-1) s =
      ∑ a : Fin (k+2) → LocalChoice q,
        (∏ j,signedLocalWeight q (physicalWord s j) (a j))*chainKernel k q a := by
  unfold mixedModel weightedSum
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  cases h : active k i <;> simp [mixedWeight,physicalWord,h]

/-- All actual target offset coefficients follow from the native
physical full coefficient identification, by exact local update
transport. The hypothesis hbase is precisely the remaining
physical quotient/cross-leading identification, not a transfer
identity; native full coefficient theorem was already accepted. -/
theorem mixed_actual_transport (k q : ℕ) (hq : 0<q)
    (P : Poly (k+2)) (A B : Fin (k+2) → ℕ)
    (hA : ∀ i,earlyPowerBound P (i,false) (A i))
    (hB : ∀ i,active k i=true → 1≤B i)
    (hbase : ∀ s,validWord (active k) s →
      mixedCoeff P A B (fun _ => q-1) s =
        MvPolynomial.coeff (exponentVector (requestedExponent q (physicalWord s)))
          (shiftedProjectedPolynomial (k+2) q (physicalM (k+2) q)))
    (offset : Fin (k+2) → ℕ) (s : Fin (k+2) → Bool)
    (hs : validWord (active k) s) :
    mixedCoeff P A B offset s=
      commonFactor k q*mixedModel q (active k) (chainKernel k q) offset s := by
  classical
  let F := mixedCoeff P A B
  let G := fun o w => commonFactor k q*mixedModel q (active k) (chainKernel k q) o w
  change F offset s=G offset s
  apply transport_updates F G (validWord (active k)) (validWord_update (active k))
    (fun _ => q-1) offset
  · intro w hw
    unfold F G
    rw [hbase w hw,actual_coefficient_full_choice k q hq,nativeModel_eq]
  · intro o w i p hw
    have hb : w i=true → 1≤B i := by
      intro ht
      have ha : active k i=true := by
        cases h : active k i
        · have hh := hw i h
          rw [ht] at hh
          contradiction
        · rfl
      exact hB i ha
    unfold F
    have he : Function.update o i (o i)=o := by
      funext j
      by_cases h : j=i
      · subst j; simp
      · simp [Function.update_of_ne h]
    rw [mixedCoeff_update P A B o w i p (o i) hb (hA i),he]
  · intro o w i p hw
    unfold G
    rw [mixedModel_update q (active k) (chainKernel k q) o w i p hw]
    cases h : w i <;> simp [h] <;> ring
  · exact hs

/-- At physical target p=2 (offset one) the exact transported
local model is the paper's target full weight, not a newly
defined target coefficient. -/
theorem targetModel_eq (k q : ℕ) (hq : 0<q) (s : Fin (k+2) → Bool) :
    mixedModel q (active k) (chainKernel k q) (fun _ => 1) s =
      ∑ a : Fin (k+2) → LocalChoice q,
        (∏ j,targetFullWeight k q (internalWord s) j (a j))*chainKernel k q a := by
  unfold mixedModel weightedSum
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hi := i.isLt
  by_cases h0 : i.val=0
  · simp [mixedWeight,active,targetFullWeight,h0]
  by_cases hN : i.val=k+1
  · simp [mixedWeight,active,targetFullWeight,h0,hN]
  have hp : 0 < i.val := by omega
  have hlt : i.val < k+1 := by omega
  have ha : active k i=true := by simp [active,hp,hlt]
  have he : Fin.castSucc (⟨i.val-1,by omega⟩ : Fin k).succ=i := by
    apply Fin.ext
    change i.val-1+1=i.val
    omega
  have he' : (⟨1+(i.val-1),by omega⟩ : Fin (k+2)) = i := by apply Fin.ext; dsimp; omega
  have hq1 : 1≤q := hq
  have hs : internalWord s (⟨i.val-1,by omega⟩ : Fin k)=s i := by
    unfold internalWord
    exact congrArg s he
  simp only [mixedWeight,ha,if_true,targetFullWeight,dif_neg h0,dif_neg hN,hs,targetLocalWeight,Nat.cast_sub hq1,Nat.cast_one] <;> ring

/-- For p = 2, the quotient bounds and the initial coefficient identity
transport the pair readout to the stated row product. -/
theorem transported_target_rows (k q : ℕ) (hq : 0<q)
    (P : Poly (k+2)) (A B : Fin (k+2) → ℕ)
    (hA : ∀ i,earlyPowerBound P (i,false) (A i))
    (hB : ∀ i,active k i=true → 1≤B i)
    (hbase : ∀ s,validWord (active k) s →
      mixedCoeff P A B (fun _ => q-1) s =
        MvPolynomial.coeff (exponentVector (requestedExponent q (physicalWord s)))
          (shiftedProjectedPolynomial (k+2) q (physicalM (k+2) q)))
    (s : Fin (k+2) → Bool) (hs : validWord (active k) s) :
    mixedCoeff P A B (fun _ => 1) s =
      commonFactor k q*(-(q : ℝ))*
        ((targetRowProduct (parameter (q : ℝ)) k (internalWord s) (leftRow q)).1*parameter (q : ℝ)+
         (targetRowProduct (parameter (q : ℝ)) k (internalWord s) (leftRow q)).2*(parameter (q : ℝ)-2)) := by
  rw [mixed_actual_transport k q hq P A B hA hB hbase _ s hs,
    targetModel_eq k q hq s,target_full_chain_rows k q hq]
  ring

end FQHEResearch.JainTargetTransportActual

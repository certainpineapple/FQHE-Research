import FQHEResearch.JainElectronicEndpointContraction

open scoped BigOperators
namespace FQHEResearch.JainElectronicNativeRows
open FQHEResearch.JainElectronicEndpointContraction
open FQHEResearch.JainElectronicFullChoice
open FQHEResearch.JainElectronicChoiceChain
open FQHEResearch.JainElectronicNativeTransfer
open FQHEResearch.JainElectronicSequentialSweep
open FQHEResearch.JainElectronicRequestedWord
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainLocalTransfer
open FQHEResearch.JainPairPrefix

/-- Native S_q row step before target-p Vandermonde remultiplication.
Only upper-left entry differs from original p=2 M_S. -/
noncomputable def nativeRowStep (q : ℕ) (s : Bool) (z : ℝ×ℝ) : ℝ×ℝ :=
  if s then
    (z.1*(-(q : ℝ)-3-parameter (q : ℝ))-z.2*parameter (q : ℝ),
      z.1*parameter (q : ℝ)+z.2*(parameter (q : ℝ)-2))
  else (z.1,0)

theorem nativeStep_affine (q : ℕ) (hq : 0<q) (s : Bool) (z : ℝ×ℝ) :
    (fun v => nativeWeight q s (fun u => rowFn z u*(1+u+v))) =
      rowFn (nativeRowStep q s z) := by
  funext v
  have hqR : (q : ℝ)≠0 := by exact_mod_cast hq.ne'
  cases s
  · simp [nativeWeight,markedPairBlock_R,rowFn,nativeRowStep] <;> ring
  · simp [nativeWeight,markedPairBlock_S q hq,rowFn,nativeRowStep,parameter]
    field_simp [hqR]
    <;> ring

noncomputable def nativeRowProduct (q : ℕ) :
    (n : ℕ) → (Fin n → Bool) → (ℝ×ℝ) → (ℝ×ℝ)
  | 0,_,z => z
  | n+1,s,z => nativeRowProduct q n (fun i => s i.succ) (nativeRowStep q (s 0) z)

theorem nativeSweep_rows (q : ℕ) (hq : 0<q) (n : ℕ)
    (s : Fin n → Bool) (z : ℝ×ℝ) (v : ℝ) :
    nativeSweep q n s (rowFn z) v=rowFn (nativeRowProduct q n s z) v := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [nativeSweep,nativeStep_affine q hq,ih]
    rfl

noncomputable def leftRow (q : ℕ) : ℝ×ℝ :=
  (-(q : ℝ)*parameter (q : ℝ),-(q : ℝ)*(2-parameter (q : ℝ)))

def internalWord {k : ℕ} (s : Fin (k+2) → Bool) : Fin k → Bool :=
  fun i => s (Fin.castSucc i.succ)

/-- Literal actual full projected q coefficient for the Eq7 word.
Both actual endpoint pair constraints are enforced. This is the
full unnormalized q-native row product, not merely a model. -/
theorem actual_coefficient_native_rows (k q : ℕ) (hq : 0<q)
    (s : Fin (k+2) → Bool) (hL : s 0=true)
    (hR : s (Fin.last (k+1))=true) :
    MvPolynomial.coeff (exponentVector (requestedExponent q s))
      (shiftedProjectedPolynomial (k+2) q (physicalM (k+2) q)) =
      commonFactor k q*(-(q : ℝ))*
        ((nativeRowProduct q k (internalWord s) (leftRow q)).1*parameter (q : ℝ)+
          (nativeRowProduct q k (internalWord s) (leftRow q)).2*(parameter (q : ℝ)-2)) := by
  rw [actual_coefficient_full_choice k q hq s,full_choice_endpoint_sweep]
  have hinit : (fun y => ∑ b : LocalChoice q,
      signedLocalWeight q (s (Fin.castSucc 0)) b*((q : ℝ)*coord q b)*(1+coord q b+y)) =
      rowFn (leftRow q) := by
    funext y
    have h0 : (Fin.castSucc (0 : Fin (k+1)) : Fin (k+2))=0 := Fin.ext rfl
    rw [h0,hL]
    have he : (∑ b : LocalChoice q,
      signedLocalWeight q true b*((q : ℝ)*coord q b)*(1+coord q b+y)) =
        ∑ b : LocalChoice q,signedLocalWeight q true b*
          ((q : ℝ)*coord q b*(1+coord q b+y)) := by
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [he,nativeEndpoint q hq]
    unfold rowFn leftRow
    ring
  have hs (v : ℝ) :
      indexedSweep (coord q) (k+1)
        (fun j => signedLocalWeight q (s (Fin.castSucc j)))
          (fun u => (q : ℝ)*u) v=
      rowFn (nativeRowProduct q k (internalWord s) (leftRow q)) v := by
    simp only [indexedSweep]
    rw [hinit]
    change indexedSweep (coord q) k (fun j => signedLocalWeight q (internalWord s j))
      (rowFn (leftRow q)) v=_
    rw [indexedSweep_is_native q hq,nativeSweep_rows q hq]
  simp_rw [hR,hs]
  have he :
      (∑ b : LocalChoice q,signedLocalWeight q true b*((q : ℝ)*coord q b)*
        rowFn (nativeRowProduct q k (internalWord s) (leftRow q)) (coord q b)) =
      ∑ b : LocalChoice q,signedLocalWeight q true b*
        ((q : ℝ)*coord q b*
        rowFn (nativeRowProduct q k (internalWord s) (leftRow q)) (coord q b)) := by
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [he,rightEndpoint_row q hq]
  ring

/-- At q=2, native row step IS the paper's target-p=2 transfer
exactly, without invoking any p≠q factor conversion. -/
theorem nativeRowStep_q2 (s : Bool) (z : ℝ×ℝ) :
    nativeRowStep 2 s z=rsRowStep (parameter 2) s z := by
  cases s <;> simp [nativeRowStep,rsRowStep,parameter] <;> ring <;> simp

end FQHEResearch.JainElectronicNativeRows

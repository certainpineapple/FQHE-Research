import FQHEResearch.JainCurveProbeWords
import FQHEResearch.JainCalibrationActual
import FQHEResearch.JainA04LiteralD

open Matrix
namespace FQHEResearch.JainPhysicalCurveProbes
open FQHEResearch.JainCurveProbeWords
open FQHEResearch.JainCalibrationActual
open FQHEResearch.JainRDNativeRows
open FQHEResearch.JainA04LiteralD
open FQHEResearch.JainA04LiteralMatrices
open FQHEResearch.JainRDInternalCoordinates
open FQHEResearch.JainRDFluxInvariant
open FQHEResearch.JainLocalTransfer
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainA04Original

def wordOfList (w : List Bool) {b : ℕ} (h : w.length=b) : Fin b→Bool :=
  fun i=>w.get (Fin.cast h.symm i)

theorem rawList_word (x : ℝ) (w : List Bool) (b : ℕ) (h : w.length=b) :
    rawList x w=rawRow x (wordOfList w h) := by
  subst b
  unfold rawList rawRow
  rw [rdListRows_get]
  rfl

/-- Exact electronic R/D probe, normalized by its actual root
coefficient, equals the verified literal polynomial row word. -/
theorem actual_list_probe (k p q : ℕ) (hp : 0<p) (hq : 0<q)
    (Q : Poly (k+3))
    (hQ : unshiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)=
      (orderedVandermonde (k+3))^(q-1)*Q)
    (w : List Bool) (h : w.length=k+1) :
    (parameter (q:ℝ))^2*
      (actualRDCoeff (k+1) p ((orderedVandermonde (k+3))^(p-1)*Q)
          (extendWord (wordOfList w h)) /
       rootCoeff (k+1) p ((orderedVandermonde (k+3))^(p-1)*Q))=
      rawList (parameter (q:ℝ)) w := by
  rw [actual_raw_normalized k p q hp hq Q hQ,rawList_word _ w (k+1) h]

/-- Literal §3 X² translated-power probes are actual
electronic coefficient functionals, with correct word length. -/
theorem actual_curve_probe (k p q j : ℕ) (hp : 0<p) (hq : 0<q)
    (hj : 2*j≤k) (Q : Poly (k+3))
    (hQ : unshiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)=
      (orderedVandermonde (k+3))^(q-1)*Q) :
    let w := probeWord j (k-2*j)
    let h : w.length=k+1 := by rw [probeWord_length]; omega
    (parameter (q:ℝ))^2*
      (actualRDCoeff (k+1) p ((orderedVandermonde (k+3))^(p-1)*Q)
          (extendWord (wordOfList w h)) /
       rootCoeff (k+1) p ((orderedVandermonde (k+3))^(p-1)*Q))=
      (parameter (q:ℝ))^2*(-(parameter (q:ℝ)+2))^j := by
  dsimp only
  rw [actual_list_probe k p q hp hq Q hQ,probeWord_raw]

/-- D-row step is the literal original MD matrix, verified
once for all real x and rows. -/
theorem D_step (x : ℝ) (z : ℝ×ℝ) :
    rowVector (rdRowStep x true z)=Matrix.vecMul (rowVector z) (MD x) := by
  funext i
  fin_cases i <;>
    simp [rdRowStep,rowVector,MD,MS,MR,Matrix.vecMul,Matrix.dotProduct,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem allD_rows (x : ℝ) (b : ℕ) (z : ℝ×ℝ) :
    rowVector (rdRowProduct x b (fun _=>true) z)=Matrix.vecMul (rowVector z) (MD x^b) := by
  induction b generalizing z with
  | zero => simp [rdRowProduct]
  | succ b ih =>
    rw [rdRowProduct,ih,D_step,pow_succ']
    funext i
    change (∑ j : Fin 2,(∑ k : Fin 2,rowVector z k*MD x k j)*(MD x^b) j i)=
      ∑ k : Fin 2,rowVector z k*(∑ j : Fin 2,MD x k j*(MD x^b) j i)
    simp only [Fin.sum_univ_two] <;> ring

theorem allD_rawRow (x : ℝ) (b : ℕ) :
    rawRow x (fun _ : Fin b=>true)=(-2:ℝ)^b*(2*((b:ℝ)+2)*x-4) := by
  rw [← allD_raw x b,← allD_rows]
  simp [rawRow,rowVector,endpointColumn,Matrix.dotProduct,Fin.sum_univ_two]

/-- §3's final all-D independent cusp section is also an
actual normalized physical coefficient, including n=3. -/
theorem actual_allD_probe (k p q : ℕ) (hp : 0<p) (hq : 0<q)
    (Q : Poly (k+3))
    (hQ : unshiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)=
      (orderedVandermonde (k+3))^(q-1)*Q) :
    (parameter (q:ℝ))^2*
      (actualRDCoeff (k+1) p ((orderedVandermonde (k+3))^(p-1)*Q)
          (extendWord (fun _ : Fin (k+1)=>true)) /
       rootCoeff (k+1) p ((orderedVandermonde (k+3))^(p-1)*Q))=
      (-2:ℝ)^(k+1)*(2*((k:ℝ)+3)*parameter (q:ℝ)-4) := by
  rw [actual_raw_normalized k p q hp hq Q hQ,allD_rawRow]
  push_cast
  ring

end FQHEResearch.JainPhysicalCurveProbes

import FQHEResearch.JainA01PhysicalSpectatorRows
import FQHEResearch.JainPhysicalCurveProbes
import FQHEResearch.JainCuspHyperplaneSpan

open scoped BigOperators
namespace FQHEResearch.JainA01SpectatorTestSections
open FQHEResearch.JainA01SpectatorSplit
open FQHEResearch.JainA01PhysicalSpectatorRows
open FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainA02OriginalEq4
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainPhysicalCurveProbes
open FQHEResearch.JainCurveProbeWords
open FQHEResearch.JainCalibrationActual
open FQHEResearch.JainRDNativeRows
open FQHEResearch.JainLocalTransfer
open FQHEResearch.JainCuspNormal
open FQHEResearch.JainCuspHyperplaneSpan
open FQHEResearch.JainCuspShiftedPowers
open Polynomial

theorem raw_prefix_list {r : ℕ} (x : ℝ) (a b : Bool) (w : List Bool)
    (h : w.length=r) :
    rawRow x (prefixWord a b (wordOfList w h))=rawList x (a::b::w) := by
  subst r
  unfold rawRow prefixWord wordOfList rawList
  simp only [rdRowProduct,Fin.cons_zero,Fin.cons_succ,rdListRows]
  rw [rdListRows_get]
  rfl

def outerProbe (r j : ℕ) (hj : 1+2*j≤r) : Fin r→Bool :=
  wordOfList (probeWord j (r-1-2*j)) (by rw [probeWord_length]; omega)

/-- Exact physically realizable original Eq27 test, using the
same weighted spectator tuple for all three genuine coordinates. -/
theorem Eq27_weighted_value (r p q j : ℕ) (hp : 0<p) (hj : 1+2*j≤r) :
    let t:=physicalParameter (p-1)
    let x:=physicalParameter q
    weightedTarget r p (outerProbe r j hj) (stateVec (r+1) p q)=
      (12*t-8)*(t-x)*x^2*(-(x+2))^j := by
  dsimp only
  let x:=parameter ((q+1:ℕ):ℝ)
  have hA : rawRow x (prefixWord false false (outerProbe r j hj))=
      x^2*(-(x+2))^j := by
    unfold outerProbe
    rw [raw_prefix_list]
    exact (Eq26_raw x j (r-1-2*j)).1
  have hB : rawRow x (prefixWord false true (outerProbe r j hj))=
      x^2*(-(x+2))^j*(-(x+2)) := by
    unfold outerProbe
    rw [raw_prefix_list]
    exact (Eq26_raw x j (r-1-2*j)).2.1
  have hC : rawRow x (prefixWord true true (outerProbe r j hj))=
      x^2*(-(x+2))^j*12 := by
    unfold outerProbe
    rw [raw_prefix_list]
    exact (Eq26_raw x j (r-1-2*j)).2.2
  rw [weightedTarget_value r p q hp]
  change 16*(physicalParameter (p-1)-1)*((rawRow x _):ℂ)+
      (12*physicalParameter (p-1)-8)*((rawRow x _):ℂ)+
      physicalParameter (p-1)^2*((rawRow x _):ℂ)=_
  rw [hA,hB,hC]
  push_cast
  unfold x
  rw [physicalParameter_eq]
  ring

/-- Same literal MD Jordan formula in affine row coordinates,
a convenient corollary for the Eq28 prefix contractions. -/
theorem D_rows_explicit (x : ℝ) (r : ℕ) (z : ℝ×ℝ) :
    rdRowProduct x r (fun _=>true) z=
      ((-2:ℝ)^r*(z.1+(r:ℝ)*x*(z.1+z.2)/2),
       (-2:ℝ)^r*(z.2-(r:ℝ)*x*(z.1+z.2)/2)) := by
  induction r generalizing z with
  | zero => apply Prod.ext <;> simp [rdRowProduct]
  | succ r ih =>
    simp only [rdRowProduct]
    rw [ih]
    apply Prod.ext <;>
      simp [rdRowStep,Nat.cast_succ,pow_succ] <;> ring

theorem Eq28_RA (x : ℝ) (r : ℕ) :
    rawRow x (prefixWord false false (fun _ : Fin r=>true))=
      x^2*(-2:ℝ)^r*((r:ℝ)+1) := by
  unfold rawRow prefixWord
  simp only [rdRowProduct,Fin.cons_zero,Fin.cons_succ,rdRowStep,Bool.false_eq_true,if_false]
  rw [D_rows_explicit]
  simp
  ring

theorem Eq28_RB (x : ℝ) (r : ℕ) :
    rawRow x (prefixWord false true (fun _ : Fin r=>true))=
      x^2*(-2:ℝ)^(r+1)*((r:ℝ)+2) := by
  unfold rawRow prefixWord
  simp only [rdRowProduct,Fin.cons_zero,Fin.cons_succ,rdRowStep,Bool.false_eq_true,if_false,if_true,
    Prod.fst,Prod.snd]
  rw [D_rows_explicit]
  simp [pow_succ]
  ring

theorem Eq28_RC (x : ℝ) (r : ℕ) :
    rawRow x (prefixWord true true (fun _ : Fin r=>true))=
      (-2:ℝ)^(r+2)*(2*((r:ℝ)+4)*x-4) := by
  have hw : prefixWord true true (fun _ : Fin r=>true)=(fun _=>true) := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro l; rfl
  rw [hw,allD_rawRow]
  push_cast
  ring

noncomputable def kernelTest (r p j : ℕ) (hj : 1+2*j≤r) : Polynomial ℂ :=
  let t:=physicalParameter (p-1)
  C (12*t-8)* (C t-X)*X^2*T^j

noncomputable def cuspTest (r p : ℕ) : Polynomial ℂ :=
  let t:=physicalParameter (p-1)
  C (16*(t-1)*(-2:ℂ)^r*((r:ℂ)+1)+
    (12*t-8)*(-2:ℂ)^(r+1)*((r:ℂ)+2))*X^2+
    C (t^2*(-2:ℂ)^(r+2))*(C (2*((r:ℂ)+4))*X-4)

/-- The first physical section is literally the polynomial in Eq27. -/
theorem kernel_section_eq (r p j : ℕ) (hp : 0<p) (hj : 1+2*j≤r) :
    (measuredSection (r+1) p hp (weightedTarget r p (outerProbe r j hj))).val=
      kernelTest r p j hj := by
  apply section_unique_values
  intro q
  rw [measuredSection_eval,Eq27_weighted_value r p q j hp hj]
  simp only [kernelTest,T,eval_mul,eval_C,eval_sub,eval_X,eval_pow]
  rw [show (-2:ℂ)-physicalParameter q=-(physicalParameter q+2) by ring]

/-- The second physical section is the polynomial with the
literal original Eq28 coefficients. -/
theorem cusp_section_eq (r p : ℕ) (hp : 0<p) :
    (measuredSection (r+1) p hp (weightedTarget r p (fun _=>true))).val=cuspTest r p := by
  apply section_unique_values
  intro q
  rw [measuredSection_eval,weightedTarget_value r p q hp]
  rw [Eq28_RA,Eq28_RB,Eq28_RC]
  push_cast
  have hx : ((parameter ((q:ℝ)+1)):ℂ)=physicalParameter q := by
    simpa only [Nat.cast_add,Nat.cast_one] using physicalParameter_eq q
  rw [hx]
  simp [cuspTest] <;> ring <;> simp

theorem cuspTest_zero (r p : ℕ) :
    (cuspTest r p).eval 0=-4*(-2:ℂ)^(r+2)*(physicalParameter (p-1))^2 := by
  simp [cuspTest]
  ring

end FQHEResearch.JainA01SpectatorTestSections

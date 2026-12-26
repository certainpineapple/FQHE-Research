import FQHEResearch.JainA01SpectatorSplit

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA01PhysicalSpectatorRows
open FQHEResearch.JainA01SpectatorSplit
open FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainA02OriginalEq4
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainOriginalSixConstraint
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainRDInternalCoordinates
open FQHEResearch.JainRDFluxInvariant
open FQHEResearch.JainA04Original
open FQHEResearch.JainCalibrationActual
open FQHEResearch.JainLocalTransfer
open FQHEResearch.JainCuspNormal

noncomputable def outerWeight {r : ℕ} (p : ℕ) (v z : Fin r→Bool) : ℝ :=
  ∏ i,localRD p (v i) (z i)

noncomputable def prefixCoeff (k p : ℕ) (m : Block (k+3) false→ℕ) (a b : Bool) :
    W k p→ₗ[ℂ]ℂ :=
  ((localRD p a false*localRD p b false:ℝ):ℂ)•coeffW k p m false false+
  ((localRD p a false*localRD p b true:ℝ):ℂ)•coeffW k p m false true+
  ((localRD p a true*localRD p b false:ℝ):ℂ)•coeffW k p m true false+
  ((localRD p a true*localRD p b true:ℝ):ℂ)•coeffW k p m true true

noncomputable def weightedPrefix (r p : ℕ) (a b : Bool) (v : Fin r→Bool) :
    W (r+1) p→ₗ[ℂ]ℂ :=
  ∑ z : Fin r→Bool,(outerWeight p v z:ℂ)•prefixCoeff (r+1) p (spectatorExp p z) a b

noncomputable def weightedTarget (r p : ℕ) (v : Fin r→Bool) :
    W (r+1) p→ₗ[ℂ]ℂ :=
  ∑ z : Fin r→Bool,(outerWeight p v z:ℂ)•targetMeasure (r+1) p (spectatorExp p z)

theorem prefixCoeff_A (k p : ℕ) (m : Block (k+3) false→ℕ) (f : W k p) :
    prefixCoeff k p m false false f=measureA k p m f := by
  simp [prefixCoeff,measureA,localRD,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]

theorem prefixCoeff_B (k p : ℕ) (m : Block (k+3) false→ℕ) (f : W k p) :
    prefixCoeff k p m false true f=measureB k p m f := by
  simp [prefixCoeff,measureB,measureA,localRD,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  <;> ring

theorem prefixCoeff_C_state (k p q : ℕ) (hp : 0<p) (m : Block (k+3) false→ℕ) :
    prefixCoeff k p m true true (stateVec k p q)=measureC k p m (stateVec k p q) := by
  have h:=(actual_measures_normal k p q hp m).1
  unfold measureE measureA at h
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at h
  unfold prefixCoeff measureC measureA
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  simp [localRD]
  push_cast
  linear_combination ((p:ℂ)+1)*h

/-- Actual prefix/spectator sums on the original normalized
physical family equal the respective genuine row-transfer values. -/
theorem weightedPrefix_value (r p q : ℕ) (hp : 0<p)
    (a b : Bool) (v : Fin r→Bool) :
    weightedPrefix r p a b v (stateVec (r+1) p q)=
      (rawRow (parameter ((q+1:ℕ):ℝ)) (prefixWord a b v):ℂ) := by
  let P:=commonP (r+1) p q
  let c:=normScale (r+1) p q
  have h:=actual_raw_normalized (r+1) p (q+1) hp (by omega)
    (nativeResidual (r+1) (q+1)) (nativeResidual_spec (r+1) (q+1))
    (prefixWord a b v)
  have h' : c*actualRDCoeff (r+2) p P (extendWord (prefixWord a b v))=
      rawRow (parameter ((q+1:ℕ):ℝ)) (prefixWord a b v) := by
    unfold c normScale
    change (parameter ((q+1:ℕ):ℝ))^2/rootCoeff (r+2) p P*
      actualRDCoeff (r+2) p P (extendWord (prefixWord a b v))=_
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact h
  rw [actual_prefix_RD r p hp P a b v] at h'
  have h'':=congrArg (fun x:ℝ=>(x:ℂ)) h'
  push_cast at h'' ⊢
  rw [← h'']
  unfold weightedPrefix
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,prefixCoeff,
    LinearMap.add_apply,coeffW_value]
  push_cast
  change (∑ z : Fin r→Bool, (outerWeight p v z:ℂ)*_) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  unfold outerWeight
  change _ = _
  push_cast
  dsimp only [c,P]
  ring

/-- Fixed t normal applied to the physically allowed common
spectator weights. Importantly, the replaced C-coordinate uses
the actual E=-4A relation on the measured family, not a model. -/
theorem weightedTarget_value (r p q : ℕ) (hp : 0<p)
    (v : Fin r→Bool) :
    let t:=physicalParameter (p-1)
    let x:=parameter ((q+1:ℕ):ℝ)
    weightedTarget r p v (stateVec (r+1) p q)=
      16*(t-1)*(rawRow x (prefixWord false false v):ℂ)+
        (12*t-8)*(rawRow x (prefixWord false true v):ℂ)+
        t^2*(rawRow x (prefixWord true true v):ℂ) := by
  dsimp only
  rw [← weightedPrefix_value r p q hp false false v,
    ← weightedPrefix_value r p q hp false true v,
    ← weightedPrefix_value r p q hp true true v]
  unfold weightedTarget weightedPrefix
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [prefixCoeff_A,prefixCoeff_B,prefixCoeff_C_state (r+1) p q hp]
  unfold targetMeasure
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

end FQHEResearch.JainA01PhysicalSpectatorRows

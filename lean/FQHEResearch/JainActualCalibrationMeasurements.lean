import FQHEResearch.JainCalibrationSlices

namespace FQHEResearch.JainActualCalibrationMeasurements
open MvPolynomial
open FQHEResearch.JainCalibrationSlices
open FQHEResearch.JainCalibrationActual
open FQHEResearch.JainActualLocalFunctional
open FQHEResearch.JainPhysicalCalibration
open FQHEResearch.JainCalibration
open FQHEResearch.JainAnyTargetActual
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainLocalTransfer
open FQHEResearch.JainOrderedParticle

theorem remove_calibration_scale (x r z v : ℝ) (hx : x≠0) (hr : r≠0)
    (h : x^2*(z/r)=v) : z=(r/x^2)*v := by
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (pow_ne_zero 2 hx)).2
  field_simp [hr] at h
  calc
    z*x^2 = v*r := by simpa [mul_comm] using h
    _ = r*v := mul_comm _ _

/-- Literal N6 actual slice calibration of the four independent
linear functionals in Eq17 and reduced Eq20. Its coefficient
scale is the nonzero physical root divided by x². -/
theorem calibration6_measurements (p q : ℕ) (hp : 0<p) (hq : 0<q) (Q : Poly 3)
    (hQ : unshiftedProjectedPolynomial 3 q (physicalM 3 q)=
      (orderedVandermonde 3)^(q-1)*Q) :
    let P := (orderedVandermonde 3)^(p-1)*Q
    let u := ordinarySlice (by decide : 3≤3) p 0 P
    let x := parameter (q:ℝ)
    let k := rootCoeff 1 p P/x^2
    k≠0 ∧ A p u=0 ∧ B p u=k*x^2 ∧ C p u=k*(8-12*x) ∧ E p u= -4*A p u := by
  dsimp only
  let P := (orderedVandermonde 3)^(p-1)*Q
  let x := parameter (q:ℝ)
  let r := rootCoeff 1 p P
  let u := ordinarySlice (by decide : 3≤3) p 0 P
  change r/x^2≠0 ∧ A p u=0 ∧ B p u=(r/x^2)*x^2 ∧
    C p u=(r/x^2)*(8-12*x) ∧ E p u= -4*A p u
  have hx : x≠0 := by unfold x parameter; positivity
  have hr : r≠0 := actual_any_target_root_ne 0 p q hp hq Q hQ
  have h00 := coeff6_forbidden p q hp hq Q hQ false
  have h10 := coeff6_forbidden p q hp hq Q hQ true
  change coeff6 p P false false=0 at h00
  change coeff6 p P true false=0 at h10
  have h := physicalU_exact p q hp hq Q hQ
  change physicalU p x P=colU x at h
  have hb := congrArg (fun z : ℝ×ℝ×ℝ=>z.2.1) h
  have hc := congrArg (fun z : ℝ×ℝ×ℝ=>z.2.2) h
  change x^2*((coeff6 p P false true+((p:ℝ)+1)*coeff6 p P false false)/r)=x^2 at hb
  change x^2*((coeff6 p P true true+((p:ℝ)+1)*(coeff6 p P false true+coeff6 p P true false)+
    ((p:ℝ)+1)^2*coeff6 p P false false)/r)=8-12*x at hc
  have hB := remove_calibration_scale x r _ _ hx hr hb
  have hC := remove_calibration_scale x r _ _ hx hr hc
  have hs (a b : Bool) : MvPolynomial.coeff (shifted16 p a b) u=coeff6 p P a b :=
    calibration6_coeff p hp P a b
  refine ⟨div_ne_zero hr (pow_ne_zero 2 hx),?_,?_,?_,?_⟩
  · simpa [A,coeffL,hs] using h00
  · simpa [B,A,coeffL,hs,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] using hB
  · simp [h00,h10] at hC
    simpa [FQHEResearch.JainActualLocalFunctional.C,A,coeffL,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hs,h00,h10] using hC
  · simp [E,A,coeffL,hs,h00,h10]

/-- Literal N8 actual slice, with final pair fixed to the
actual root spectator indices. All values follow the original
normalized chain, not a rank premise. -/
theorem calibration8_measurements (p q : ℕ) (hp : 0<p) (hq : 0<q) (Q : Poly 4)
    (hQ : unshiftedProjectedPolynomial 4 q (physicalM 4 q)=
      (orderedVandermonde 4)^(q-1)*Q) :
    let P := (orderedVandermonde 4)^(p-1)*Q
    let v := ordinarySlice (by decide : 3≤4) p (spectator8 p) P
    let x := parameter (q:ℝ)
    let k := rootCoeff 2 p P/x^2
    k≠0 ∧ A p v=k*x^2 ∧ B p v=k*(-4*x^2) ∧ C p v=k*(32*x-16) ∧ E p v= -4*A p v := by
  dsimp only
  let P := (orderedVandermonde 4)^(p-1)*Q
  let x := parameter (q:ℝ)
  let r := rootCoeff 2 p P
  let v := ordinarySlice (by decide : 3≤4) p (spectator8 p) P
  change r/x^2≠0 ∧ A p v=(r/x^2)*x^2 ∧ B p v=(r/x^2)*(-4*x^2) ∧
    C p v=(r/x^2)*(32*x-16) ∧ E p v= -4*A p v
  have hx : x≠0 := by unfold x parameter; positivity
  have hr : r≠0 := actual_any_target_root_ne 1 p q hp hq Q hQ
  have hE := physicalV_E p q hp hq Q hQ
  dsimp only at hE
  change coeff8 p P true false+((p:ℝ)+1)*coeff8 p P false false= -4*coeff8 p P false false at hE
  have h := physicalV_exact p q hp hq Q hQ
  change physicalV p x P=colV x at h
  have ha := congrArg (fun z : ℝ×ℝ×ℝ=>z.1) h
  have hb := congrArg (fun z : ℝ×ℝ×ℝ=>z.2.1) h
  have hc := congrArg (fun z : ℝ×ℝ×ℝ=>z.2.2) h
  change x^2*(coeff8 p P false false/r)=x^2 at ha
  change x^2*((coeff8 p P false true+((p:ℝ)+1)*coeff8 p P false false)/r)= -4*x^2 at hb
  change x^2*((coeff8 p P true true+((p:ℝ)+1)*(coeff8 p P false true+coeff8 p P true false)+
    ((p:ℝ)+1)^2*coeff8 p P false false)/r)=32*x-16 at hc
  have hA := remove_calibration_scale x r _ _ hx hr ha
  have hB := remove_calibration_scale x r _ _ hx hr hb
  have hC := remove_calibration_scale x r _ _ hx hr hc
  rw [reduce_C (p:ℝ) _ _ _ _ hE] at hC
  have hs (a b : Bool) : MvPolynomial.coeff (shifted16 p a b) v=coeff8 p P a b :=
    calibration8_coeff p hp P a b
  refine ⟨div_ne_zero hr (pow_ne_zero 2 hx),?_,?_,?_,?_⟩
  · simpa [A,coeffL,hs] using hA
  · simpa [B,A,coeffL,hs,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] using hB
  · simpa [FQHEResearch.JainActualLocalFunctional.C,A,coeffL,hs,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] using hC
  · simpa [E,A,coeffL,hs,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] using hE

end FQHEResearch.JainActualCalibrationMeasurements

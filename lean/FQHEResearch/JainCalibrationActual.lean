import FQHEResearch.JainPhysicalCalibration

open FQHEResearch
namespace FQHEResearch.JainCalibrationActual
open FQHEResearch.JainPhysicalCalibration
open FQHEResearch.JainAnyTargetActual
open FQHEResearch.JainRDNormalized
open FQHEResearch.JainRDNativeRows
open FQHEResearch.JainRDFluxInvariant
open FQHEResearch.JainRDInternalCoordinates
open FQHEResearch.JainA04Original
open FQHEResearch.JainElectronicNativeNormalization
open FQHEResearch.JainElectronicNativeRows
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainLocalTransfer

noncomputable def rootCoeff (k p : ℕ) (P : Poly (k+2)) : ℝ :=
  MvPolynomial.coeff (exponentVector (physicalExponentP p (fun _ : Fin (k+2)=>false))) P

noncomputable def rawRow {k : ℕ} (x : ℝ) (w : Fin k→Bool) : ℝ :=
  let z := rdRowProduct x k w (x,2-x)
  z.1*x+z.2*(x-2)

theorem actual_raw_normalized (k p q : ℕ) (hp : 0<p) (hq : 0<q)
    (Q : Poly (k+3))
    (hQ : unshiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)=
      (orderedVandermonde (k+3))^(q-1)*Q)
    (w : Fin (k+1)→Bool) :
    (parameter (q:ℝ))^2*
      (actualRDCoeff (k+1) p ((orderedVandermonde (k+3))^(p-1)*Q) (extendWord w) /
       rootCoeff (k+1) p ((orderedVandermonde (k+3))^(p-1)*Q))=
      rawRow (parameter (q:ℝ)) w := by
  unfold rootCoeff
  rw [actual_RD_normalized k p q hp hq Q hQ (extendWord w),extend_internal]
  unfold rawRow unitLeft
  have hx : parameter (q:ℝ)≠0 := by unfold parameter; positivity
  field_simp [hx]
  <;> ring

theorem raw_one_D (x : ℝ) :
    rawRow x (oneWord true)=8-12*x := by
  simp [rawRow,oneWord,rdRowProduct,rdRowStep] <;> ring

theorem raw_two_RR (x : ℝ) :
    rawRow x (twoWord false false)=x^2 := by
  simp [rawRow,twoWord,rdRowProduct,rdRowStep] <;> ring

theorem raw_two_RD (x : ℝ) :
    rawRow x (twoWord false true)=-4*x^2 := by
  simp [rawRow,twoWord,rdRowProduct,rdRowStep] <;> ring

theorem raw_two_DR (x : ℝ) :
    rawRow x (twoWord true false)=-4*x^2 := by
  simp [rawRow,twoWord,rdRowProduct,rdRowStep] <;> ring

theorem raw_two_DD (x : ℝ) :
    rawRow x (twoWord true true)=32*x-16 := by
  simp [rawRow,twoWord,rdRowProduct,rdRowStep] <;> ring

theorem coeff6_root (p : ℕ) (hp : 0<p) (P : Poly 3) :
    coeff6 p P false true=rootCoeff 1 p P := by
  unfold coeff6 rootCoeff
  rw [eq16Six_word p hp false]
  have he : extendWord (oneWord false)=(fun _ : Fin 3=>false) := by
    funext i
    simp [extendWord,oneWord]
  rw [he]

theorem coeff8_root (p : ℕ) (hp : 0<p) (P : Poly 4) :
    coeff8 p P false false=rootCoeff 2 p P := by
  unfold coeff8 rootCoeff
  rw [eq16Eight_word p hp false false]
  have hw (j : Fin 2) : twoWord false false j=false := by fin_cases j <;> rfl
  have he : extendWord (twoWord false false)=(fun _ : Fin 4=>false) := by
    funext i
    unfold extendWord
    split
    · exact hw _
    · rfl
  rw [he]

theorem coeff8_B (p : ℕ) (hp : 0<p) (P : Poly 4) :
    actualRDCoeff 2 p P (extendWord (twoWord false true))=
      coeff8 p P false true+((p:ℝ)+1)*coeff8 p P false false := by
  rw [coeff8_RD p hp]
  simp [localRD] <;> ring

theorem coeff8_E (p : ℕ) (hp : 0<p) (P : Poly 4) :
    actualRDCoeff 2 p P (extendWord (twoWord true false))=
      coeff8 p P true false+((p:ℝ)+1)*coeff8 p P false false := by
  rw [coeff8_RD p hp]
  simp [localRD] <;> ring

theorem coeff8_C (p : ℕ) (hp : 0<p) (P : Poly 4) :
    actualRDCoeff 2 p P (extendWord (twoWord true true))=
      coeff8 p P true true+((p:ℝ)+1)*(coeff8 p P false true+coeff8 p P true false)+
        ((p:ℝ)+1)^2*coeff8 p P false false := by
  rw [coeff8_RD p hp]
  simp [localRD] <;> ring

/-- Original physical A,B,tilde C coordinates of X²Y at N6,
for every p,q>0, with actual six ordinary exponents. -/
noncomputable def physicalU (p : ℕ) (x : ℝ) (P : Poly 3) : ℝ×ℝ×ℝ :=
  (x^2*(coeff6 p P false false/rootCoeff 1 p P),
   x^2*((coeff6 p P false true+((p:ℝ)+1)*coeff6 p P false false)/rootCoeff 1 p P),
   x^2*((coeff6 p P true true+((p:ℝ)+1)*(coeff6 p P false true+coeff6 p P true false)+
      ((p:ℝ)+1)^2*coeff6 p P false false)/rootCoeff 1 p P))

/-- The corresponding true physical N8 coordinates. -/
noncomputable def physicalV (p : ℕ) (x : ℝ) (P : Poly 4) : ℝ×ℝ×ℝ :=
  (x^2*(coeff8 p P false false/rootCoeff 2 p P),
   x^2*((coeff8 p P false true+((p:ℝ)+1)*coeff8 p P false false)/rootCoeff 2 p P),
   x^2*((coeff8 p P true true+((p:ℝ)+1)*(coeff8 p P false true+coeff8 p P true false)+
      ((p:ℝ)+1)^2*coeff8 p P false false)/rootCoeff 2 p P))

/-- Literal original Eq19 N6 column, not the prior abstract
weighted calibration model. -/
theorem physicalU_exact (p q : ℕ) (hp : 0<p) (hq : 0<q) (Q : Poly 3)
    (hQ : unshiftedProjectedPolynomial 3 q (physicalM 3 q)=
      (orderedVandermonde 3)^(q-1)*Q) :
    physicalU p (parameter (q:ℝ)) ((orderedVandermonde 3)^(p-1)*Q)=colU (parameter (q:ℝ)) := by
  let P := (orderedVandermonde 3)^(p-1)*Q
  have ha := coeff6_forbidden p q hp hq Q hQ false
  have he := coeff6_forbidden p q hp hq Q hQ true
  change coeff6 p P false false=0 at ha
  change coeff6 p P true false=0 at he
  have hr : rootCoeff 1 p P≠0 := actual_any_target_root_ne 0 p q hp hq Q hQ
  have hroot := coeff6_root p hp P
  have hD := actual_raw_normalized 0 p q hp hq Q hQ (oneWord true)
  change (parameter (q:ℝ))^2*(actualRDCoeff 1 p P (extendWord (oneWord true))/rootCoeff 1 p P)=_ at hD
  rw [coeff6_R_D p hp,raw_one_D] at hD
  change physicalU p (parameter (q:ℝ)) P=colU (parameter (q:ℝ))
  unfold physicalU colU
  simp only [ha,he,mul_zero,add_zero,zero_add,zero_div]
  rw [hD]
  rw [hroot,div_self hr,mul_one]

/-- Literal original Eq19 N8 column with the actual final pair
root spectator exponents. -/
theorem physicalV_exact (p q : ℕ) (hp : 0<p) (hq : 0<q) (Q : Poly 4)
    (hQ : unshiftedProjectedPolynomial 4 q (physicalM 4 q)=
      (orderedVandermonde 4)^(q-1)*Q) :
    physicalV p (parameter (q:ℝ)) ((orderedVandermonde 4)^(p-1)*Q)=colV (parameter (q:ℝ)) := by
  let P := (orderedVandermonde 4)^(p-1)*Q
  have hr : rootCoeff 2 p P≠0 := actual_any_target_root_ne 1 p q hp hq Q hQ
  have hroot := coeff8_root p hp P
  have hB := actual_raw_normalized 1 p q hp hq Q hQ (twoWord false true)
  change (parameter (q:ℝ))^2*(actualRDCoeff 2 p P (extendWord (twoWord false true))/rootCoeff 2 p P)=_ at hB
  rw [coeff8_B p hp,raw_two_RD] at hB
  have hC := actual_raw_normalized 1 p q hp hq Q hQ (twoWord true true)
  change (parameter (q:ℝ))^2*(actualRDCoeff 2 p P (extendWord (twoWord true true))/rootCoeff 2 p P)=_ at hC
  rw [coeff8_C p hp,raw_two_DD] at hC
  unfold physicalV colV
  change ((parameter (q:ℝ))^2*(coeff8 p P false false/rootCoeff 2 p P),_,_)=_
  rw [hB,hC,hroot,div_self hr,mul_one]

/-- The true N8 calibrated E=-4A relation in ordinary labelled
coefficients; N6 has both E,A zero by physical flux. -/
theorem physicalV_E (p q : ℕ) (hp : 0<p) (hq : 0<q) (Q : Poly 4)
    (hQ : unshiftedProjectedPolynomial 4 q (physicalM 4 q)=
      (orderedVandermonde 4)^(q-1)*Q) :
    let P := (orderedVandermonde 4)^(p-1)*Q
    coeff8 p P true false+((p:ℝ)+1)*coeff8 p P false false=
      -4*coeff8 p P false false := by
  let P := (orderedVandermonde 4)^(p-1)*Q
  have hr : rootCoeff 2 p P≠0 := actual_any_target_root_ne 1 p q hp hq Q hQ
  have hx : parameter (q:ℝ)≠0 := by unfold parameter; positivity
  have hroot := coeff8_root p hp P
  have hE := actual_raw_normalized 1 p q hp hq Q hQ (twoWord true false)
  change (parameter (q:ℝ))^2*(actualRDCoeff 2 p P (extendWord (twoWord true false))/rootCoeff 2 p P)=_ at hE
  rw [coeff8_E p hp,raw_two_DR] at hE
  change coeff8 p P true false+((p:ℝ)+1)*coeff8 p P false false= -4*coeff8 p P false false
  have hh : (coeff8 p P true false+((p:ℝ)+1)*coeff8 p P false false)/rootCoeff 2 p P = -4 :=
    mul_left_cancel₀ (pow_ne_zero 2 hx) (hE.trans (by ring))
  have hh' := (div_eq_iff hr).mp hh
  rw [← hroot] at hh'
  exact hh'

end FQHEResearch.JainCalibrationActual

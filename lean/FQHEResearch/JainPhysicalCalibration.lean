import FQHEResearch.JainRDInternalCoordinates
import FQHEResearch.JainRDNormalized
import FQHEResearch.JainAnyTargetFluxBound
import FQHEResearch.JainCalibration
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

open scoped BigOperators
namespace FQHEResearch.JainPhysicalCalibration
open FQHEResearch
open FQHEResearch.JainRDInternalCoordinates
open FQHEResearch.JainRDFluxInvariant
open FQHEResearch.JainRDNativeRows
open FQHEResearch.JainRDNormalized
open FQHEResearch.JainAnyTargetActual
open FQHEResearch.JainAnyTargetFluxBound
open FQHEResearch.JainA04Original
open FQHEResearch.JainTargetTransportActual
open FQHEResearch.JainElectronicRequestedWord
open FQHEResearch.JainElectronicNativeRows
open FQHEResearch.JainElectronicNativeNormalization
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainLocalTransfer

def bit (b : Bool) : ℕ := if b then 1 else 0

/-- Literal original Eq16 six exponents, including the extreme
third-pair coefficient that is absent at the N6 flux. -/
def eq16Six (p : ℕ) (a b : Bool) (c : Fin 3×Bool) : ℕ :=
  if c.1.val=0 then (if c.2 then p-1 else 0)
  else if c.1.val=1 then (if c.2 then 3*p+1-bit a else 2*p+bit a)
  else (if c.2 then 5*p+2-bit b else 4*p+1+bit b)

/-- Literal Eq16 at N8 with the final spectator pair fixed
to the actual all-R root indices. -/
def eq16Eight (p : ℕ) (a b : Bool) (c : Fin 4×Bool) : ℕ :=
  if c.1.val=0 then (if c.2 then p-1 else 0)
  else if c.1.val=1 then (if c.2 then 3*p+1-bit a else 2*p+bit a)
  else if c.1.val=2 then (if c.2 then 5*p+2-bit b else 4*p+1+bit b)
  else if c.2 then 7*p+2 else 6*p+3

def oneWord (b : Bool) : Fin 1→Bool := fun _=>b
def twoWord (a b : Bool) : Fin 2→Bool := ![a,b]

theorem eq16Six_word (p : ℕ) (hp : 0<p) (a : Bool) :
    eq16Six p a true=physicalExponentP p (extendWord (oneWord a)) := by
  funext c
  rcases c with ⟨j,b⟩
  fin_cases j <;> cases b <;> cases a <;>
    simp [eq16Six,physicalExponentP,requestedExponent,physicalWord,active,extendWord,oneWord,bit] <;> omega

theorem eq16Eight_word (p : ℕ) (hp : 0<p) (a b : Bool) :
    eq16Eight p a b=physicalExponentP p (extendWord (twoWord a b)) := by
  funext c
  rcases c with ⟨j,d⟩
  fin_cases j <;> cases d <;> cases a <;> cases b <;>
    simp [eq16Eight,physicalExponentP,requestedExponent,physicalWord,active,extendWord,twoWord,bit] <;> omega

def oneEquiv : Bool ≃ (Fin 1→Bool) where
  toFun := oneWord
  invFun s := s 0
  left_inv _ := rfl
  right_inv s := by funext i; fin_cases i; rfl

def twoEquiv : Bool×Bool ≃ (Fin 2→Bool) where
  toFun a := twoWord a.1 a.2
  invFun s := (s 0,s 1)
  left_inv a := by rcases a with ⟨a,b⟩; rfl
  right_inv s := by funext i; fin_cases i <;> rfl

theorem rd_one_D (p : ℕ) (F : (Fin 3→Bool)→ℝ) :
    rdTransform p (active 1) (extendWord (oneWord true)) F =
      F (extendWord (oneWord true))+((p:ℝ)+1)*F (extendWord (oneWord false)) := by
  rw [rdTransform_internal,← oneEquiv.sum_comp,Fintype.sum_bool]
  simp [oneEquiv,oneWord,localRD,Fin.prod_univ_one] <;> ring

theorem rd_two (p : ℕ) (w0 w1 : Bool) (F : (Fin 4→Bool)→ℝ) :
    rdTransform p (active 2) (extendWord (twoWord w0 w1)) F =
      localRD p w0 false*localRD p w1 false*F (extendWord (twoWord false false))+
      localRD p w0 false*localRD p w1 true*F (extendWord (twoWord false true))+
      localRD p w0 true*localRD p w1 false*F (extendWord (twoWord true false))+
      localRD p w0 true*localRD p w1 true*F (extendWord (twoWord true true)) := by
  rw [rdTransform_internal,← twoEquiv.sum_comp,Fintype.sum_prod_type,Fintype.sum_bool]
  simp_rw [Fintype.sum_bool]
  simp [twoEquiv,twoWord,Fin.prod_univ_two] <;> ring

noncomputable def coeff6 (p : ℕ) (P : Poly 3) (a b : Bool) : ℝ :=
  MvPolynomial.coeff (exponentVector (eq16Six p a b)) P

noncomputable def coeff8 (p : ℕ) (P : Poly 4) (a b : Bool) : ℝ :=
  MvPolynomial.coeff (exponentVector (eq16Eight p a b)) P

/-- Finite flux forbids the actual last pair when j=0 at N6. -/
theorem coeff6_forbidden (p q : ℕ) (hp : 0<p) (hq : 0<q)
    (Q : Poly 3)
    (hQ : unshiftedProjectedPolynomial 3 q (physicalM 3 q)=
      (orderedVandermonde 3)^(q-1)*Q) (a : Bool) :
    coeff6 p ((orderedVandermonde 3)^(p-1)*Q) a false=0 := by
  unfold coeff6
  apply target_outside_zero 0 p q hp hq Q hQ _ ((2:Fin 3),true)
  simp [eq16Six,bit] <;> omega

theorem coeff6_R_D (p : ℕ) (hp : 0<p) (P : Poly 3) :
    actualRDCoeff 1 p P (extendWord (oneWord true))=
      coeff6 p P true true+((p:ℝ)+1)*coeff6 p P false true := by
  unfold actualRDCoeff
  rw [rd_one_D]
  simp only [← eq16Six_word p hp,coeff6]

/-- Exact Eq17 four combinations from actual N8 ordinary
coefficients, not Fock coefficients or an unspecified frame. -/
theorem coeff8_RD (p : ℕ) (hp : 0<p) (P : Poly 4) (a b : Bool) :
    actualRDCoeff 2 p P (extendWord (twoWord a b))=
      localRD p a false*localRD p b false*coeff8 p P false false+
      localRD p a false*localRD p b true*coeff8 p P false true+
      localRD p a true*localRD p b false*coeff8 p P true false+
      localRD p a true*localRD p b true*coeff8 p P true true := by
  unfold actualRDCoeff
  rw [rd_two]
  simp only [← eq16Eight_word p hp,coeff8]

end FQHEResearch.JainPhysicalCalibration

import FQHEResearch.JainOriginalSixConstraint
import FQHEResearch.JainA02OriginalEq4

open MvPolynomial
namespace FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainOriginalSixConstraint
open FQHEResearch.JainA02OriginalEq4
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainActualQuotientExtrema
open FQHEResearch.JainCuspNormal
open FQHEResearch.JainCuspSections
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixNativeRank
open FQHEResearch.JainPhysicalCalibration
open FQHEResearch.JainSixEndpointNative
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainLocalTransfer
open FQHEResearch.JainCalibrationActual

noncomputable def coeffW (k p : ℕ) (m : Block (k+3) false→ℕ) (a b : Bool) :
    W k p→ₗ[ℂ]ℂ where
  toFun f:=MvPolynomial.coeff (exponentVector (combineOutput (by omega : 3≤k+3)
    (fun i=>eq16Six p a b (endpointColFrame i)) m)) f.val
  map_add' _ _:=by exact MvPolynomial.coeff_add _ _ _
  map_smul' _ _:=by simp [MvPolynomial.coeff_smul]

noncomputable def measureA (k p : ℕ) (m : Block (k+3) false→ℕ) :=
  coeffW k p m false false
noncomputable def measureB (k p : ℕ) (m : Block (k+3) false→ℕ) :=
  coeffW k p m false true+((p:ℂ)+1)•measureA k p m
noncomputable def measureC (k p : ℕ) (m : Block (k+3) false→ℕ) :=
  coeffW k p m true true+((p:ℂ)+1)•coeffW k p m false true-
    (4*((p:ℂ)+1))•measureA k p m
noncomputable def measureE (k p : ℕ) (m : Block (k+3) false→ℕ) :=
  coeffW k p m true false+((p:ℂ)+1)•measureA k p m

noncomputable def commonP (k p q : ℕ) :=
  (orderedVandermonde (k+3))^(p-1)*nativeResidual k (q+1)
noncomputable def normScale (k p q : ℕ) : ℝ :=
  (parameter ((q+1:ℕ):ℝ))^2/rootCoeff (k+1) p (commonP k p q)

theorem coeffW_value (k p q : ℕ) (m : Block (k+3) false→ℕ) (a b : Bool) :
    coeffW k p m a b (stateVec k p q)=
      ((normScale k p q*aij (by omega : 3≤k+3) p (commonP k p q) m a b:ℝ):ℂ) := by
  change MvPolynomial.coeff _ (hatState k p q)=_
  unfold hatState normScale commonP aij
  rw [MvPolynomial.coeff_smul,MvPolynomial.coeff_map,smul_eq_mul]
  push_cast
  rfl

theorem actual_measures_normal (k p q : ℕ) (hp : 0<p)
    (m : Block (k+3) false→ℕ) :
    let x:=physicalParameter q
    let f:=stateVec k p q
    measureE k p m f= -4*measureA k p m f ∧
    16*(x-1)*measureA k p m f+(12*x-8)*measureB k p m f+
      x^2*measureC k p m f=0 := by
  have hQ := nativeResidual_spec k (q+1)
  have hn : nativeResidual k (q+1)≠0 := by
    intro hz
    exact native_polynomial_ne_zero k (q+1) (by omega)
      (by rw [shifted_eq_particleMonomial_mul,hQ,hz,mul_zero,mul_zero])
  have hr := physical_six_constraint (k+3) p (q+1) (by omega) hp
    (by omega) (nativeResidual k (q+1)) hn hQ m
  dsimp only at hr ⊢
  have hE:=congrArg (fun x:ℝ=>(x:ℂ)) hr.1
  have hL:=congrArg (fun x:ℝ=>(x:ℂ)) hr.2
  simp only [dot3,normal,Prod.fst,Prod.snd] at hL
  push_cast at hE hL
  have he : measureE k p m (stateVec k p q) =
      -4*measureA k p m (stateVec k p q) := by
    unfold measureE measureA
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,coeffW_value]
    push_cast
    unfold commonP at *
    linear_combination (normScale k p q:ℂ)*hE
  refine ⟨he,?_⟩
  rw [← physicalParameter_eq]
  unfold measureB measureC measureA
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,coeffW_value]
  push_cast
  unfold commonP at *
  linear_combination (normScale k p q:ℂ)*hL

noncomputable def sectionA (k p : ℕ) (hp : 0<p) (m : Block (k+3) false→ℕ) :
    Polynomial ℂ := (measuredSection k p hp (measureA k p m)).val
noncomputable def sectionB (k p : ℕ) (hp : 0<p) (m : Block (k+3) false→ℕ) :
    Polynomial ℂ := (measuredSection k p hp (measureB k p m)).val
noncomputable def sectionC (k p : ℕ) (hp : 0<p) (m : Block (k+3) false→ℕ) :
    Polynomial ℂ := (measuredSection k p hp (measureC k p m)).val

/-- Literal L283 polynomial identity for every actual spectator
on the same physical Eq4 realization, with no assumed sections. -/
theorem original_physical_normal_identity (k p : ℕ) (hp : 0<p)
    (m : Block (k+3) false→ℕ) :
    normalPolynomial (sectionA k p hp m) (sectionB k p hp m) (sectionC k p hp m)=0 := by
  apply normalPolynomial_identically _ _ _ physicalParameter physicalParameter_injective
  intro q
  unfold sectionA sectionB sectionC
  rw [measuredSection_eval,measuredSection_eval,measuredSection_eval]
  exact (actual_measures_normal k p q hp m).2

/-- The actual physical first two section coordinates vanish to
second order at the cusp. This is the literal original L289,
not merely the abstract conditional normal-cusp lemma. -/
theorem original_physical_cusp_dvd (k p : ℕ) (hp : 0<p)
    (m : Block (k+3) false→ℕ) :
    (Polynomial.X:Polynomial ℂ)^2∣sectionA k p hp m ∧
      (Polynomial.X:Polynomial ℂ)^2∣sectionB k p hp m := by
  apply normal_cusp_dvd (k+3) _ _ (sectionC k p hp m)
  · exact (measuredSection k p hp (measureA k p m)).prop.2
  · exact (measuredSection k p hp (measureB k p m)).prop.2
  · exact original_physical_normal_identity k p hp m

/-- A01 includes all spectator functionals in target hyperplane,
with p fixed as target parameter and q varying only state. -/
noncomputable def targetMeasure (k p : ℕ) (m : Block (k+3) false→ℕ) :
    W k p→ₗ[ℂ]ℂ :=
  let t:=physicalParameter (p-1)
  (16*(t-1))•measureA k p m+(12*t-8)•measureB k p m+t^2•measureC k p m

theorem original_target_measure_zero (k p : ℕ) (hp : 0<p)
    (m : Block (k+3) false→ℕ) :
    targetMeasure k p m (stateVec k p (p-1))=0 := by
  unfold targetMeasure
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  exact (actual_measures_normal k p (p-1) hp m).2

theorem original_target_section (k p : ℕ) (hp : 0<p)
    (m : Block (k+3) false→ℕ) :
    target (k+3) ((k+4)/2) (physicalParameter (p-1))
      (measuredSection k p hp (targetMeasure k p m)).val := by
  refine ⟨(measuredSection k p hp (targetMeasure k p m)).prop,?_⟩
  rw [measuredSection_eval]
  exact original_target_measure_zero k p hp m

end FQHEResearch.JainA03PhysicalCusp

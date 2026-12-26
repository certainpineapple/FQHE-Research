import FQHEResearch.JainPhysicalCurveProbes
import FQHEResearch.JainA02CurveRealization
import FQHEResearch.JainActualVandermondeDivisibility
import FQHEResearch.JainA02AlgebraicZeroUpper

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA04Original
open FQHEResearch.JainPhysicalCurveProbes
open FQHEResearch.JainRDFluxInvariant
open FQHEResearch.JainAnyTargetActual
open FQHEResearch.JainTargetTransportActual
open FQHEResearch.JainCalibrationActual
open FQHEResearch.JainCurveProbeWords
open FQHEResearch.JainRDInternalCoordinates
open FQHEResearch.JainActualVandermondeDivisibility
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainLocalTransfer
open FQHEResearch.JainA02CurveRealization
open FQHEResearch.JainCurveSectionBasis
open FQHEResearch.JainCuspNormal
open FQHEResearch.JainOrderedParticle

abbrev CPoly (n : ℕ) := MvPolynomial (Fin n×Bool) ℂ

/-- A complex-linear realization of the actual R/D electronic
coefficient measurement, using exactly the existing finite
physical weights and ordinary monomial exponents. -/
noncomputable def rdLinear (k p : ℕ) (w : Fin (k+2)→Bool) :
    CPoly (k+2)→ₗ[ℂ]ℂ where
  toFun P:=∑ s : Fin (k+2)→Bool,
    ((∏ i,rdMix p (active k) w i (s i)):ℂ)*
      MvPolynomial.coeff (exponentVector (physicalExponentP p s)) P
  map_add' := by
    intro P Q
    simp [MvPolynomial.coeff_add,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c P
    simp only [MvPolynomial.coeff_smul,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro s _
    ring

theorem rdLinear_map_real (k p : ℕ) (w : Fin (k+2)→Bool) (P : Poly (k+2)) :
    rdLinear k p w (MvPolynomial.map Complex.ofRealHom P)=
      (actualRDCoeff k p P w:ℂ) := by
  unfold rdLinear actualRDCoeff rdTransform
  have hhom : ∀ r:ℝ,Complex.ofRealHom r=(r:ℂ) := fun _=>rfl
  simp only [LinearMap.coe_mk,AddHom.coe_mk,MvPolynomial.coeff_map,hhom,
    Complex.ofReal_sum,Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro s _
  push_cast <;> rfl

/-- Arbitrary physical native q division picked exclusively
from the already actual projected Vandermonde divisibility.
No A03 rank or six coefficient theorem enters this choice. -/
noncomputable def nativeResidual (k q : ℕ) : Poly (k+3) :=
  Classical.choose (actual_unshifted_vandermonde_dvd (t:=k+2) q (physicalM (k+3) q))

theorem nativeResidual_spec (k q : ℕ) :
    unshiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)=
      (orderedVandermonde (k+3))^(q-1)*nativeResidual k q :=
  Classical.choose_spec (actual_unshifted_vandermonde_dvd (t:=k+2) q (physicalM (k+3) q))

/-- The exact original Eq3 normalized polynomial X² Y(q),
with q indexed by positive natural q+1. No empirical curve
fit, and the denominator is the proved physical root coeff. -/
noncomputable def hatState (k p q : ℕ) : CPoly (k+3) :=
  let P := (orderedVandermonde (k+3))^(p-1)*nativeResidual k (q+1)
  (((parameter ((q+1:ℕ):ℝ))^2/rootCoeff (k+1) p P:ℝ):ℂ)•
    MvPolynomial.map Complex.ofRealHom P

theorem hatState_measure (k p q : ℕ) (w : Fin (k+3)→Bool) :
    rdLinear (k+1) p w (hatState k p q)=
      (((parameter ((q+1:ℕ):ℝ))^2*
        (actualRDCoeff (k+1) p
          ((orderedVandermonde (k+3))^(p-1)*nativeResidual k (q+1)) w/
          rootCoeff (k+1) p ((orderedVandermonde (k+3))^(p-1)*nativeResidual k (q+1)))):ℂ) := by
  unfold hatState
  rw [map_smul,rdLinear_map_real,smul_eq_mul]
  push_cast <;> ring

theorem physicalParameter_eq (q : ℕ) :
    ((parameter ((q+1:ℕ):ℝ)):ℂ)=physicalParameter q := by
  simp [parameter,physicalParameter,Complex.ofReal_div,Complex.ofReal_add,Nat.cast_succ]

/-- Exact physical R(DR)^j probe equals its prescribed V_n
polynomial section on every positive native q. -/
theorem hatState_curve_probe (k p q j : ℕ) (hp : 0<p) (hj : 2*j≤k) :
    let w:=probeWord j (k-2*j)
    let hw : w.length=k+1:=by rw [probeWord_length]; omega
    rdLinear (k+1) p (extendWord (wordOfList w hw)) (hatState k p q)=
      (physicalParameter q)^2*(-(physicalParameter q+2))^j := by
  dsimp only
  rw [hatState_measure,← physicalParameter_eq]
  have h := actual_curve_probe k p (q+1) j hp (by omega) hj _
    (nativeResidual_spec k (q+1))
  dsimp only at h
  exact_mod_cast h

theorem hatState_allD (k p q : ℕ) (hp : 0<p) :
    rdLinear (k+1) p (extendWord (fun _ : Fin (k+1)=>true)) (hatState k p q)=
      (cuspProbe (k+3)).eval (physicalParameter q) := by
  rw [hatState_measure]
  have h := actual_allD_probe k p (q+1) hp (by omega) _
    (nativeResidual_spec k (q+1))
  calc
    _ = (-2:ℂ)^(k+1)*(2*((k:ℂ)+3)*((parameter ((q+1:ℕ):ℝ)):ℂ)-4) := by
      exact_mod_cast h
    _ = _ := by
      rw [physicalParameter_eq]
      unfold cuspProbe
      simp [Nat.cast_add] <;> ring

noncomputable def W (k p : ℕ) : Submodule ℂ (CPoly (k+3)) :=
  Submodule.span ℂ (Set.range (hatState k p))

/-- Actual W_n dual realization, using only the explicit
physical state family and a matching full-space upper bound.
The upper is supplied by A02 after the actual zero-mode
inclusion theorem; never assumed in other coefficient proofs. -/
theorem actual_W_curve (k p : ℕ) (hp : 0<p)
    [FiniteDimensional ℂ (W k p)]
    (hUpper : Module.finrank ℂ (W k p)≤(k+4)/2) :
    Module.finrank ℂ (W k p)=(k+4)/2 ∧
    (∀ L : W k p→ₗ[ℂ]ℂ,∃! f : Polynomial ℂ,FQHEResearch.JainCuspSections.V (k+3) ((k+4)/2) f ∧
      ∀ q,L ⟨hatState k p q,Submodule.subset_span (Set.mem_range_self q)⟩=f.eval (physicalParameter q)) := by
  let d:=(k+4)/2
  let v : ℕ→W k p := fun q=>⟨hatState k p q,Submodule.subset_span (Set.mem_range_self q)⟩
  let probe0 := (rdLinear (k+1) p (extendWord (fun _ : Fin (k+1)=>true))).comp (W k p).subtype
  let probeJ (j : Fin (d-1)) : W k p→ₗ[ℂ]ℂ :=
    let w:=probeWord j.val (k-2*j.val)
    let hw : w.length=k+1 := by
      rw [probeWord_length]
      have hj:=j.isLt
      dsimp [d] at hj
      omega
    (rdLinear (k+1) p (extendWord (wordOfList w hw))).comp (W k p).subtype
  have h0 (q : ℕ) : probe0 (v q)=(cuspProbe (k+3)).eval (physicalParameter q) :=
    hatState_allD k p q hp
  have hj (q : ℕ) (j : Fin (d-1)) : probeJ j (v q)=
      (physicalParameter q)^2*(-(physicalParameter q+2))^j.val := by
    have hji:=j.isLt
    dsimp [d] at hji
    exact hatState_curve_probe k p q j.val hp (by omega)
  obtain ⟨hDim,hF,_⟩ := curve_realization (k+3) d (by dsimp [d]; omega) hUpper v physicalParameter
    physicalParameter_injective probe0 probeJ h0 hj
  exact ⟨hDim,hF⟩

end FQHEResearch.JainA02ActualCurve

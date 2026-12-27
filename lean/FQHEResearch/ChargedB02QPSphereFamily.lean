import FQHEResearch.ChargedB02QPGridOrder
import FQHEResearch.ChargedB02QPPhysicalTensorPolynomial
import FQHEResearch.ChargedB02Superpose

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- Choose the quadratic spinor lifts once for the entire branch.
In particular the three rows do not depend on the occupied subset
or the coefficients of the state being read out. -/
theorem chargedB02QPCommonRows (P m a c : ℕ) (hc : c=m+2)
    (F0 F1 F2 : Fin a→ℂ[X])
    (hF : ∀ i,chargedCoeffBound (m+3) (F0 i) ∧
      chargedCoeffBound (m+3) (F1 i) ∧ chargedCoeffBound (m+3) (F2 i))
    (hC : ∀ i,chargedB02HighestC (F0 i) (F1 i) (F2 i)=X^i.val) :
    let Ahi := fun i=>chargedQPSecondPhysicalA ((P+m+2:ℕ):ℂ) (F0 i) (F1 i) (F2 i)
    let Bhi := fun i=>chargedQPSecondPhysicalB ((P+m+2:ℕ):ℂ) (F0 i) (F1 i) (F2 i)
    ∃ U V W : ChargedQPLabel c a→ℂ[X],
      (∀ r,chargedCoeffBound (m+3) (U r) ∧ chargedCoeffBound (m+3) (V r) ∧ chargedCoeffBound (m+3) (W r)) ∧
      ∀ q,2*q≤P→∀ (T : (Fin (q+1)→ChargedQPLabel c a)→ℂ) (l : List (Fin (q+1))),
        l.Nodup→(∀ i,i∈l)→
        MvPolynomial.C ((chargedQPQuadraticDen (P+m))^(q+1))*
          chargedQPPhysicalTensorPolynomial T (chargedQPPhysicalLabelCoeff (P+m) U V W)=
          chargedQPProjectOnList (chargedQPLabelA c a (P:ℂ) Ahi)
            (chargedQPLabelB c a Bhi) (chargedQPLabelC c a) T l (chargedVandermonde^2) := by
  subst c
  dsimp only
  obtain ⟨U,V,W,h⟩ := chargedQPLabelQuadraticPhysical_exists P m a F0 F1 F2 hF hC
  let A := chargedQPLabelA (m+2) a (P:ℂ)
    (fun i=>chargedQPSecondPhysicalA ((P+m+2:ℕ):ℂ) (F0 i) (F1 i) (F2 i))
  let B := chargedQPLabelB (m+2) a
    (fun i=>chargedQPSecondPhysicalB ((P+m+2:ℕ):ℂ) (F0 i) (F1 i) (F2 i))
  let C₀ := chargedQPLabelC (m+2) a
  have hUV (r : ChargedQPLabel (m+2) a) :
      chargedCoeffBound (m+3) (U r) ∧ chargedCoeffBound (m+3) (V r) ∧ chargedCoeffBound (m+3) (W r) :=
    ⟨(h r).1,(h r).2.1,(h r).2.2.1⟩
  refine ⟨U,V,W,hUV,?_⟩
  intro q hP T l hn hall
  have hrow (r : ChargedQPLabel (m+2) a) (k : ℕ) (hk : k≤P) :
      (chargedQPRowAction (A r) (B r) (C₀ r) (X^k)).natDegree≤P+m := by
    dsimp only [A,B,C₀]
    rw [←(h r).2.2.2.1,←(h r).2.2.2.2.1,←(h r).2.2.2.2.2]
    exact chargedQPSecondPhysicalRow_degree P m k (U r) (V r) (W r) hk
      (hUV r).1 (hUV r).2.1 (hUV r).2.2
  have hW (r : ChargedQPLabel (m+2) a) (k : ℕ) (j : Fin (P+m+1)) (hk : k≤P) :
      chargedQPQuadraticDen (P+m)*chargedQPPhysicalLabelCoeff (P+m) U V W r k j=
        (chargedQPRowAction (A r) (B r) (C₀ r) (X^k)).coeff j.val := by
    dsimp only [A,B,C₀]
    rw [←(h r).2.2.2.1,←(h r).2.2.2.2.1,←(h r).2.2.2.2.2]
    exact chargedQPPhysicalLabelCoeff_scaled P m U V W hUV r k hk j
  exact chargedQPPhysicalTensorPolynomial_scaled A B C₀ T l hn hall hP hrow _ _ hW

/-- LLL coefficient polynomial, using the physical one-particle
amplitudes for the finite product-basis projection on the sphere. -/
noncomputable def chargedB02QPTensorMap {q b c a : ℕ} (D : ℕ)
    (T : chargedB02HighIndex b a→(Fin (q+1)→ChargedQPLabel c a)→ℂ)
    (U V W : ChargedQPLabel c a→ℂ[X]) :
    (chargedB02HighIndex b a→ℂ)→ₗ[ℂ]MvPolynomial (Fin (q+1)) ℂ :=
  chargedB02Superpose fun S=>
    chargedQPPhysicalTensorPolynomial (T S) (chargedQPPhysicalLabelCoeff D U V W)

theorem chargedB02QPSphere_recover {m a c b r h : ℕ} (hc : c=m+2)
    (F0 F1 F2 : Fin a→ℂ[X])
    (hF : ∀ i,chargedCoeffBound (m+3) (F0 i) ∧
      chargedCoeffBound (m+3) (F1 i) ∧ chargedCoeffBound (m+3) (F2 i))
    (hC : ∀ i,chargedB02HighestC (F0 i) (F1 i) (F2 i)=X^i.val)
    (T : chargedB02HighIndex b a→(Fin (r+3*h+1)→ChargedQPLabel c a)→ℂ)
    (D : MvPolynomial (Fin (r+3*h+1)) ℂ→ₗ[ℂ](chargedB02HighIndex b a→ℂ))
    (hD : ∀ Ahi Bhi : Fin a→ℂ[X],∀ f : chargedB02HighIndex b a→ℂ,
      D (∑ S,MvPolynomial.C (f S)*
        chargedQPProjectOnList (chargedQPLabelA c a ((2*(r+3*h):ℕ):ℂ) Ahi)
          (chargedQPLabelB c a Bhi) (chargedQPLabelC c a) (T S)
          (chargedQPTrimerList r h) (chargedVandermonde^2))=f) :
    let flux := 2*(r+3*h)+m
    ∃ U V W : ChargedQPLabel c a→ℂ[X],
      (∀ j,chargedCoeffBound (m+3) (U j) ∧ chargedCoeffBound (m+3) (V j) ∧
        chargedCoeffBound (m+3) (W j)) ∧
      Function.LeftInverse ((chargedQPQuadraticDen flux)^(r+3*h+1) • D)
        (chargedB02QPTensorMap flux T U V W) ∧
      Module.finrank ℂ (LinearMap.range (chargedB02QPTensorMap flux T U V W))=Nat.choose a b := by
  classical
  let P := 2*(r+3*h)
  obtain ⟨U,V,W,hUV,hproj⟩ := chargedB02QPCommonRows P m a c hc F0 F1 F2 hF hC
  refine ⟨U,V,W,hUV,chargedB02ScaledRecovery _ D _ ?_⟩
  intro f
  have hp := chargedB02QPTrimerList_perm r h
  let Ahi := fun i=>chargedQPSecondPhysicalA ((P+m+2:ℕ):ℂ) (F0 i) (F1 i) (F2 i)
  let Bhi := fun i=>chargedQPSecondPhysicalB ((P+m+2:ℕ):ℂ) (F0 i) (F1 i) (F2 i)
  refine Eq.trans (congrArg D ?_) (hD Ahi Bhi f)
  exact chargedB02Superpose_scale
    (fun S=>chargedQPPhysicalTensorPolynomial (T S) (chargedQPPhysicalLabelCoeff (P+m) U V W))
    (fun S=>chargedQPProjectOnList (chargedQPLabelA c a (P:ℂ) Ahi)
      (chargedQPLabelB c a Bhi) (chargedQPLabelC c a) (T S)
      (chargedQPTrimerList r h) (chargedVandermonde^2)) _
    (fun S=>hproj _ le_rfl (T S) _ (hp.nodup_iff.mpr (List.nodup_finRange _))
      (fun i=>hp.mem_iff.mpr (by simp))) f

end FQHEResearch

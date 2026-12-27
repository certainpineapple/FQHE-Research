import FQHEResearch.ChargedB01PowerSwapParity

namespace FQHEResearch
open scoped BigOperators

theorem chargedPowerExponent_swap {q D : ℕ} (a b : Fin (q+1))
    (j : Fin (q+1)→Fin (D+1)) :
    Finsupp.mapDomain (Equiv.swap a b) (chargedExponentVector (fun i=>(j i).val)) =
      chargedExponentVector (fun i=>((j ∘ Equiv.swap a b) i).val) := by
  let τ := Equiv.swap a b
  ext k
  obtain ⟨i,rfl⟩:=τ.surjective k
  rw [Finsupp.mapDomain_apply τ.injective]
  change (j i).val=(j (τ (τ i))).val
  simp [τ]

/-- Literal actual integrated projected polynomial transforms as
(-1)^(p+1). Hence odd p has Bose and even p has Fermi permutation
statistics, while the CF input is always exterior. -/
theorem chargedPowerActualProjection_swap (p m q : ℕ)
    (v : chargedLiteralExterior m (q+1)) (a b : Fin (q+1)) (hne : a≠b) :
    MvPolynomial.rename (Equiv.swap a b) (chargedPowerActualProjection p m q v) =
      MvPolynomial.C ((-1:ℂ)^(p+1))*chargedPowerActualProjection p m q v := by
  classical
  let τ := Equiv.swap a b
  let coeff : (Fin (q+1)→Fin (p*q+m+1))→ℂ := fun j=>
    chargedB01PowerIntegralCoeff p m (chargedPowerPhysicalBasisF p m q)
      (chargedPowerPhysicalBasisG p m q) (chargedLiteralExteriorTensorEquiv m (q+1) v).val j
  unfold chargedPowerActualProjection
  change MvPolynomial.rename τ
    (∑ j,MvPolynomial.monomial (chargedExponentVector (fun i=>(j i).val)) (coeff j))=_
  simp only [map_sum,MvPolynomial.rename_monomial,Finset.mul_sum,τ,chargedPowerExponent_swap]
  rw [←(chargedTuplePerm (J:=Fin (p*q+m+1)) τ).sum_comp]
  apply Finset.sum_congr rfl
  intro j hj
  change MvPolynomial.monomial (chargedExponentVector (fun i=>(((j ∘ τ) ∘ τ) i).val))
      (coeff (j ∘ τ)) =
      MvPolynomial.C ((-1:ℂ)^(p+1))*MvPolynomial.monomial
        (chargedExponentVector (fun i=>(j i).val)) (coeff j)
  have hjj : (j ∘ τ) ∘ τ=j := by funext i; simp [τ,Function.comp_def]
  have hcoeff : coeff (j ∘ τ)=(-1:ℂ)^(p+1)*coeff j :=
    chargedPowerActualIntegralCoeff_swap p m q v j a b hne
  rw [hjj,hcoeff,MvPolynomial.C_mul_monomial]

end FQHEResearch

import FQHEResearch.ChargedB02QPPhysicalLabelAmplitudes

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- Actual full product-basis orthogonal projection polynomial:
every allowed sphere basis coefficient is the product of actual
one-particle projected amplitudes, summed over signed Slater
and Jastrow monomial tensors. -/
noncomputable def chargedQPPhysicalTensorPolynomial {I : Type*} [Fintype I] {q D : ℕ}
    (T : (Fin (q+1)→I)→ℂ) (W : I→ℕ→Fin (D+1)→ℂ) : MvPolynomial (Fin (q+1)) ℂ :=
  ∑ j : Fin (q+1)→Fin (D+1),MvPolynomial.monomial
    (chargedExponentVector (fun i=>(j i).val)) (chargedQPPhysicalTensorCoeff T W j)

theorem chargedQPPhysicalTensorPolynomial_scaled {I : Type*} [Fintype I] {q P D : ℕ}
    (A B C : I→ℂ[X]) (T : (Fin (q+1)→I)→ℂ) (l : List (Fin (q+1)))
    (hn : l.Nodup) (hall : ∀ i,i∈l) (hP : 2*q≤P)
    (hrow : ∀ r k,k≤P→(chargedQPRowAction (A r) (B r) (C r) (X^k)).natDegree≤D)
    (W : I→ℕ→Fin (D+1)→ℂ) (z : ℂ)
    (hW : ∀ r k j,k≤P→z*W r k j=
      (chargedQPRowAction (A r) (B r) (C r) (X^k)).coeff j.val) :
    MvPolynomial.C (z^(q+1))*chargedQPPhysicalTensorPolynomial T W=
      chargedQPProjectOnList A B C T l
        ((chargedVandermonde : MvPolynomial (Fin (q+1)) ℂ)^2) := by
  classical
  let Q := chargedQPProjectOnList A B C T l
    ((chargedVandermonde : MvPolynomial (Fin (q+1)) ℂ)^2)
  have hQ := chargedQPProjectOnList_delta_flux A B C T l hn hall hP hrow
  ext d
  unfold chargedQPPhysicalTensorPolynomial
  simp only [Finset.mul_sum,MvPolynomial.C_mul_monomial,MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  by_cases h : ∀ i,d i≤D
  · let j : Fin (q+1)→Fin (D+1) := fun i=>⟨d i,by have hi:=h i; omega⟩
    have he : chargedExponentVector (fun i=>(j i).val)=d := by ext i; rfl
    rw [Finset.sum_eq_single j]
    · simp only [he,if_pos rfl]
      simpa only [he] using chargedQPPhysicalTensorCoeff_scaled A B C T l hn hall hP hrow W z hW j
    · intro j' hj' hne
      have hne' : chargedExponentVector (fun i=>(j' i).val)≠d := by
        intro hh
        apply hne
        have hf := Finsupp.equivFunOnFinite.symm.injective (hh.trans he.symm)
        funext i
        exact Fin.ext (congrFun hf i)
      simp [hne',Ne.symm hne']
    · simp
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have hz : MvPolynomial.coeff d Q=0 := by
      by_contra hh
      have hle := MvPolynomial.monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr hh)
      exact hi (hle.trans (hQ i))
    change _=MvPolynomial.coeff d Q
    rw [hz]
    apply Finset.sum_eq_zero
    intro j hj
    have he : chargedExponentVector (fun l=>(j l).val)≠d := by
      intro hh
      have hv := congrArg (fun e : Fin (q+1)→₀ℕ=>e i) hh
      change (j i).val=d i at hv
      exact hi (by rw [←hv]; exact Nat.le_of_lt_succ (j i).isLt)
    simp [he,Ne.symm he]

/-- Actual original filled lower and arbitrary third-shell rows:
the full literal differential projection is exactly the physical
product-basis orthogonal projection up to one nonzero global scalar.
No assumed row amplitude identity or assumed finite-flux range. -/
theorem chargedQPOriginalLabels_physical_projection {q : ℕ} (P m a : ℕ)
    (hP : 2*q≤P)
    (F0 F1 F2 : Fin a→ℂ[X])
    (hF : ∀ i,chargedCoeffBound (m+3) (F0 i) ∧
      chargedCoeffBound (m+3) (F1 i) ∧ chargedCoeffBound (m+3) (F2 i))
    (hC : ∀ i,chargedB02HighestC (F0 i) (F1 i) (F2 i)=X^i.val)
    (T : (Fin (q+1)→ChargedQPLabel (m+2) a)→ℂ) (l : List (Fin (q+1)))
    (hn : l.Nodup) (hall : ∀ i,i∈l) :
    let Ahi := fun i=>chargedQPSecondPhysicalA ((P+m+2:ℕ):ℂ) (F0 i) (F1 i) (F2 i)
    let Bhi := fun i=>chargedQPSecondPhysicalB ((P+m+2:ℕ):ℂ) (F0 i) (F1 i) (F2 i)
    ∃ U V W : ChargedQPLabel (m+2) a→ℂ[X],
      (∀ r,chargedCoeffBound (m+3) (U r) ∧ chargedCoeffBound (m+3) (V r) ∧ chargedCoeffBound (m+3) (W r)) ∧
      chargedQPQuadraticDen (P+m)≠0 ∧
      MvPolynomial.C ((chargedQPQuadraticDen (P+m))^(q+1))*
        chargedQPPhysicalTensorPolynomial T (chargedQPPhysicalLabelCoeff (P+m) U V W)=
        chargedQPProjectOnList (chargedQPLabelA (m+2) a (P:ℂ) Ahi)
          (chargedQPLabelB (m+2) a Bhi) (chargedQPLabelC (m+2) a) T l
          ((chargedVandermonde : MvPolynomial (Fin (q+1)) ℂ)^2) := by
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
  exact ⟨U,V,W,hUV,chargedQPQuadraticDen_ne _,chargedQPPhysicalTensorPolynomial_scaled
    A B C₀ T l hn hall hP hrow _ _ hW⟩

end FQHEResearch

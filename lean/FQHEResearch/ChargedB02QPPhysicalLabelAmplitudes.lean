import FQHEResearch.ChargedB02QPLowerQuadraticLifts
import FQHEResearch.ChargedB02QPPhysicalTensorCoeff

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- Every actual Eq6 row (not only combinations) satisfies the genuine
row-space conditions, by the actual Eq6 coordinate-basis map. -/
theorem chargedQPEq6LowRow_mem (P m : ℕ) (r : Fin (m+2)⊕Fin (m+2)) :
    (chargedQPEq6LowA (m+1) (P:ℂ) r,chargedQPEq6LowB (m+1) r)∈
      chargedOriginalRowSpace m (P:ℂ) := by
  classical
  let x : (Fin (m+2)⊕Fin (m+2))→ℂ := fun i=>if i=r then 1 else 0
  have h := (chargedQPEq6CoordinateLinear m (P:ℂ) x).property
  have hA : chargedQPEq6RowSumA m (P:ℂ) x=chargedQPEq6LowA (m+1) (P:ℂ) r := by
    unfold chargedQPEq6RowSumA
    rw [Finset.sum_eq_single r]
    · simp [x]
    · intro i hi hne; simp [x,hne]
    · simp
  have hB : chargedQPEq6RowSumB m x=chargedQPEq6LowB (m+1) r := by
    unfold chargedQPEq6RowSumB
    rw [Finset.sum_eq_single r]
    · simp [x]
    · intro i hi hne; simp [x,hne]
    · simp
  change (chargedQPEq6RowSumA m (P:ℂ) x,chargedQPEq6RowSumB m x)∈
    chargedOriginalRowSpace m (P:ℂ) at h
  rw [hA,hB] at h
  exact h

/-- Genuine physical three-conjugate-component representation of ALL
occupied labels, including all Eq6 lower rows via norm embedding.
The highest physical components are unchanged. -/
theorem chargedQPLabelQuadraticPhysical_exists (P m a : ℕ)
    (F0 F1 F2 : Fin a→ℂ[X])
    (hF : ∀ i,chargedCoeffBound (m+3) (F0 i) ∧
      chargedCoeffBound (m+3) (F1 i) ∧ chargedCoeffBound (m+3) (F2 i))
    (hC : ∀ i,chargedB02HighestC (F0 i) (F1 i) (F2 i)=X^i.val) :
    let Ahi := fun i=>chargedQPSecondPhysicalA ((P+m+2:ℕ):ℂ) (F0 i) (F1 i) (F2 i)
    let Bhi := fun i=>chargedQPSecondPhysicalB ((P+m+2:ℕ):ℂ) (F0 i) (F1 i) (F2 i)
    ∃ U V W : ChargedQPLabel (m+2) a→ℂ[X],∀ r,
      chargedCoeffBound (m+3) (U r) ∧ chargedCoeffBound (m+3) (V r) ∧
      chargedCoeffBound (m+3) (W r) ∧
      chargedQPSecondPhysicalA ((P+m+2:ℕ):ℂ) (U r) (V r) (W r)=
        chargedQPLabelA (m+2) a (P:ℂ) Ahi r ∧
      chargedQPSecondPhysicalB ((P+m+2:ℕ):ℂ) (U r) (V r) (W r)=
        chargedQPLabelB (m+2) a Bhi r ∧
      chargedB02HighestC (U r) (V r) (W r)=chargedQPLabelC (m+2) a r := by
  classical
  dsimp only
  have h (r : ChargedQPLabel (m+2) a) :
      ∃ U V W : ℂ[X],
        chargedCoeffBound (m+3) U ∧ chargedCoeffBound (m+3) V ∧ chargedCoeffBound (m+3) W ∧
        chargedQPSecondPhysicalA ((P+m+2:ℕ):ℂ) U V W=
          chargedQPLabelA (m+2) a (P:ℂ)
            (fun i=>chargedQPSecondPhysicalA ((P+m+2:ℕ):ℂ) (F0 i) (F1 i) (F2 i)) r ∧
        chargedQPSecondPhysicalB ((P+m+2:ℕ):ℂ) U V W=
          chargedQPLabelB (m+2) a
            (fun i=>chargedQPSecondPhysicalB ((P+m+2:ℕ):ℂ) (F0 i) (F1 i) (F2 i)) r ∧
        chargedB02HighestC U V W=chargedQPLabelC (m+2) a r := by
    cases r with
    | inl i =>
      have he := chargedQPEq6LowRow_mem P m i
      change chargedCoeffBound (m+2) (chargedQPEq6LowA (m+1) (P:ℂ) i) ∧
        chargedCoeffBound (m+3) (chargedQPEq6LowB (m+1) i) ∧
        (chargedQPEq6LowA (m+1) (P:ℂ) i).coeff (m+1)=
          -(P:ℂ)*(chargedQPEq6LowB (m+1) i).coeff (m+2) at he
      exact chargedQPLowerQuadraticRow_exists P m _ _ he.1 he.2.1 he.2.2
    | inr i =>
      exact ⟨F0 i,F1 i,F2 i,(hF i).1,(hF i).2.1,(hF i).2.2,rfl,rfl,hC i⟩
  choose U V W hUVW using h
  exact ⟨U,V,W,hUVW⟩

/-- Actual one-particle physical amplitude for any represented row,
with all three bounded component polynomials multiplying the same
Jastrow exponent. -/
noncomputable def chargedQPPhysicalLabelCoeff {I : Type*} (D : ℕ)
    (U V W : I→ℂ[X]) (r : I) (k : ℕ) (j : Fin (D+1)) : ℂ :=
  chargedQPQuadraticPhysicalCoeff D 0 (U r*X^k) j+
    chargedQPQuadraticPhysicalCoeff D 1 (V r*X^k) j+
    chargedQPQuadraticPhysicalCoeff D 2 (W r*X^k) j

theorem chargedQPPhysicalLabelCoeff_scaled {I : Type*} (P m : ℕ)
    (U V W : I→ℂ[X]) (hF : ∀ r,chargedCoeffBound (m+3) (U r) ∧
      chargedCoeffBound (m+3) (V r) ∧ chargedCoeffBound (m+3) (W r))
    (r : I) (k : ℕ) (hk : k≤P) (j : Fin (P+m+1)) :
    chargedQPQuadraticDen (P+m)*chargedQPPhysicalLabelCoeff (P+m) U V W r k j=
      (chargedQPRowAction
        (chargedQPSecondPhysicalA ((P+m+2:ℕ):ℂ) (U r) (V r) (W r))
        (chargedQPSecondPhysicalB ((P+m+2:ℕ):ℂ) (U r) (V r) (W r))
        (chargedB02HighestC (U r) (V r) (W r)) (X^k)).coeff j.val := by
  have hb (F : ℂ[X]) (h : chargedCoeffBound (m+3) F) :
      (F*X^k).natDegree≤P+m+2 := by
    have hF' := (chargedQP_degree_iff_coeff (m+2) F).2 h
    apply le_trans natDegree_mul_le
    rw [natDegree_X_pow]
    omega
  unfold chargedQPPhysicalLabelCoeff
  rw [chargedQPQuadraticPhysicalRow_scaled (P+m) _ _ _
    (hb _ (hF r).1) (hb _ (hF r).2.1) (hb _ (hF r).2.2)]
  rw [chargedQPSecondPhysicalRow_expand]
  rfl

end FQHEResearch

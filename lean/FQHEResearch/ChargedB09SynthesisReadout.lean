import FQHEResearch.ChargedB09RowwordSupport

namespace FQHEResearch.ChargedB09

/-- Every original row word receives exactly its exterior coefficient,
and no other word contributes. The finite sum represents the reader,
not a numerical approximation of it. -/
theorem sparseExteriorVector_sum (k h : ℕ) (x : ExteriorHilbert k h) (r : ℕ) :
    sparseExteriorVector k h x r =
      ∑ S : ExteriorRows k h, (x S / sqrtGauge S) *
        (if r=configWord S.val then 1 else 0) := by
  classical
  by_cases he : ∃ S : ExteriorRows k h, configWord S.val=r
  · obtain ⟨S,rfl⟩ := he
    rw [sparseExteriorVector_at,Finset.sum_eq_single S]
    · simp
    · intro T _ hn
      have hne : configWord S.val ≠ configWord T.val := fun h => hn
        (Subtype.ext (configWord_injective h.symm))
      simp [hne]
    · simp
  · rw [sparseExteriorVector_outside k h x r he]
    symm
    apply Finset.sum_eq_zero
    intro S _
    have hn : r ≠ configWord S.val := fun h => he ⟨S,h.symm⟩
    simp [hn]

theorem pairing_sparseExteriorVector (k h : ℕ) (x : ExteriorHilbert k h) (l : List Term) :
    pairing (liftRows (sparseExteriorVector k h x)) l =
      ∑ S : ExteriorRows k h, (x S / sqrtGauge S) *
        pairing (selectedRowProbe (configWord S.val)) l := by
  induction l with
  | nil => simp [pairing]
  | cons t l ih =>
    rw [pairing,ih]
    change (t.2:ℂ) * sparseExteriorVector k h x (t.1/65536) + _ = _
    rw [sparseExteriorVector_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    rw [pairing,selectedRowProbe]
    ring

/-- Actual selected-row coefficient identity extends linearly from
each physical determinant to the normalized finite exterior synthesis. -/
theorem synthesis_readout_coeff (k h : ℕ) (hk : 14+2*k ≤ 22)
    (x : ExteriorHilbert k h) (e : Fin 8 → Fin 18) :
    pairing (liftRows (sparseExteriorVector k h x))
      (readout k h (halfIndicesA.map (fun i => (e i).val))
        (halfIndicesB.map (fun i => (e i).val))) =
      MvPolynomial.coeff (chargedExponentVector (fun i => (e i).val))
        (exteriorSynthesis k h x) := by
  rw [pairing_sparseExteriorVector]
  change _ = MvPolynomial.coeff (chargedExponentVector (fun i => (e i).val))
    (∑ S : ExteriorRows k h, (x S / sqrtGauge S) • exteriorSlater S)
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [MvPolynomial.coeff_smul,smul_eq_mul]
  rw [readout_physicalCoeff k (configWord S.val) h
    (occupied_configWord_length S) (configWord_bound S.val) hk
    (occupied_configWord_highCount S) e]
  rw [selectedRow_configWord S]
  unfold exteriorSlater
  rw [literal_coeff]
  rfl

end FQHEResearch.ChargedB09

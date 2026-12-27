import FQHEResearch.ChargedB02DistinctCenterNonzero

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedB02AllCenters_range (n h : ℕ) (z : Fin h→ℂ) (Z : Fin (n+1)→ℂ)
    (i : Fin (n+h+1)) :
    (∃ j,chargedB02AllCenters n h z Z i=z j) ∨
      (∃ j,chargedB02AllCenters n h z Z i=Z j) := by
  induction h with
  | zero => exact Or.inr ⟨i,rfl⟩
  | succ h ih =>
    refine Fin.cases ?_ ?_ i
    · exact Or.inl ⟨0,rfl⟩
    · intro k
      rcases ih (Fin.tail z) k with ⟨j,hj⟩|⟨j,hj⟩
      · exact Or.inl ⟨j.succ,hj⟩
      · exact Or.inr ⟨j,hj⟩

theorem chargedB02AllCenters_injective (n h : ℕ) (z : Fin h→ℂ) (Z : Fin (n+1)→ℂ)
    (hz : Function.Injective z) (hZ : Function.Injective Z)
    (hcross : ∀ i j,z i≠Z j) :
    Function.Injective (chargedB02AllCenters n h z Z) := by
  induction h with
  | zero => exact hZ
  | succ h ih =>
    have ht : Function.Injective (Fin.tail z) := by
      intro i j he
      exact Fin.succ_inj.mp (hz he)
    have hc : ∀ i j,Fin.tail z i≠Z j := fun i j=>hcross i.succ j
    intro i j he
    revert he
    refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
    · intro; rfl
    · intro j he
      rcases chargedB02AllCenters_range n h (Fin.tail z) Z j with ⟨k,hk⟩|⟨k,hk⟩
      · exact False.elim (Fin.succ_ne_zero k (hz (hk.symm.trans he.symm)))
      · exact False.elim (hcross 0 k (he.trans hk))
    · intro i he
      rcases chargedB02AllCenters_range n h (Fin.tail z) Z i with ⟨k,hk⟩|⟨k,hk⟩
      · exact False.elim (Fin.succ_ne_zero k (hz (hk.symm.trans he)))
      · exact False.elim (hcross 0 k (he.symm.trans hk))
    · intro i j he
      exact Fin.succ_inj.mpr (ih (Fin.tail z) ht hc he)

theorem chargedB02PairReadout_add (n h : ℕ) (z : Fin h→ℂ)
    (P Q : MvPolynomial (Fin (chargedB02RemainingCount n h+1)) ℂ) :
    chargedB02PairReadout n h z (P+Q)=chargedB02PairReadout n h z P+chargedB02PairReadout n h z Q := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [chargedB02PairReadout,map_add,ih]

noncomputable def chargedB02PairReadoutLinear (n h : ℕ) (z : Fin h→ℂ) :
    MvPolynomial (Fin (chargedB02RemainingCount n h+1)) ℂ→ₗ[ℂ]MvPolynomial (Fin (n+1)) ℂ where
  toFun:=chargedB02PairReadout n h z
  map_add' := chargedB02PairReadout_add n h z
  map_smul' c P := by
    simpa only [Algebra.smul_def,RingHom.id_apply,MvPolynomial.algebraMap_eq] using
      chargedB02PairReadout_C_mul n h z c P

/-- Actual physical trial space for arbitrary coefficients of occupied
high-shell Slaters and the entire lowest shell filled. -/
noncomputable def chargedB02QHProjection_nonempty (κ : ℂ) (n h : ℕ)
    (f : chargedB02HighIndex h (n+h+3)→ℂ) :
    MvPolynomial (Fin (chargedB02RemainingCount n h+1)) ℂ :=
  ∑ S,MvPolynomial.C (f S)*
    chargedProjectionLinear κ
      (chargedWedgeTensor (chargedB02OccupantMatrix n h (chargedB02HighTuple S)))
      ((chargedVandermonde : MvPolynomial (Fin (chargedB02RemainingCount n h+1)) ℂ)^2)

noncomputable def chargedB02QHNumericFactor (κ : ℂ) (n h : ℕ)
    (z : Fin h→ℂ) (Z : Fin (n+1)→ℂ) : ℂ :=
  chargedB02PairScalar κ h ∅ z*
    (∏ j,chargedB02LeftWeight κ n h j)*
    (Matrix.vandermonde (chargedB02AllCenters n h z Z)).det*
    MvPolynomial.eval Z
      (chargedWCross (chargedCenterProduct (Finset.univ.image z))*
        ((chargedVandermonde : MvPolynomial (Fin (n+1)) ℂ)^2))

theorem chargedB02QHNumericFactor_nonzero (κ : ℂ) (hκ : κ≠0) (n h : ℕ)
    (z : Fin h→ℂ) (Z : Fin (n+1)→ℂ)
    (hz : Function.Injective z) (hZ : Function.Injective Z) (hcross : ∀ i j,z i≠Z j) :
    chargedB02QHNumericFactor κ n h z Z≠0 := by
  classical
  unfold chargedB02QHNumericFactor
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero
    (chargedB02PairScalar_ne_zero κ hκ h ∅ z hz (by simp)) ?_) ?_) ?_
  · exact Finset.prod_ne_zero_iff.mpr (fun j _=>chargedB02LeftWeight_nonzero κ hκ n h j)
  · exact chargedB02Vandermonde_numeric_nonzero _ (chargedB02AllCenters_injective n h z Z hz hZ hcross)
  · apply chargedB02WCross_eval_nonzero _ Z hZ
    intro j hj
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hj
    exact hcross i j he

theorem chargedB02QHProjection_readout_nonempty (κ : ℂ) (n h : ℕ)
    (z : Fin h→ℂ) (hz : Function.Injective z) (Z : Fin (n+1)→ℂ)
    (f : chargedB02HighIndex h (n+h+3)→ℂ) :
    MvPolynomial.eval Z (chargedB02PairReadout n h z (chargedB02QHProjection_nonempty κ n h f)) =
      chargedB02QHNumericFactor κ n h z Z*MvPolynomial.eval z (chargedB02HighCombination f) := by
  classical
  change MvPolynomial.eval Z (chargedB02PairReadoutLinear n h z
      (chargedB02QHProjection_nonempty κ n h f))=_
  rw [chargedB02QHProjection_nonempty,map_sum]
  simp only [map_sum,map_mul,MvPolynomial.eval_C]
  -- LinearMap is only ℂ-linear; expose scalar action without imposing a ring map.
  have he (c : ℂ) (P : MvPolynomial (Fin (chargedB02RemainingCount n h+1)) ℂ) :
      chargedB02PairReadoutLinear n h z (MvPolynomial.C c*P)=
        MvPolynomial.C c*chargedB02PairReadout n h z P :=
    chargedB02PairReadout_C_mul n h z c P
  simp only [he,map_mul,MvPolynomial.eval_C]
  simp_rw [chargedB02QHPhysicalReadout_nonempty κ n h z hz Z]
  simp only [chargedB02QHNumericFactor,chargedB02HighCombination,map_sum,map_mul,MvPolynomial.eval_C,
    chargedB02HighPoly_eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  change _=_
  unfold chargedB02HighNumeric
  have hdet : (Matrix.det (fun i j : Fin h=>z j^(chargedB02HighTuple S i).val)) = (Matrix.of (fun i j : Fin h=>z j^(chargedB02HighTuple S i).val)).det := rfl
  rw [hdet]
  ring

/-- Original +d QH recovery for all linear combinations, nonempty
unpaired branch (d≥2). This is a genuine physical projection
injectivity theorem, not assumed collision identity. -/
theorem chargedB02QHProjection_injective_nonempty (κ : ℂ) (hκ : κ≠0) (n h : ℕ) :
    Function.Injective (chargedB02QHProjection_nonempty κ n h) := by
  classical
  intro f g hf
  by_contra hne
  have hfg : f-g≠0 := fun h=>hne (sub_eq_zero.mp h)
  obtain ⟨z,hz,hv⟩ := chargedB02HighCombination_distinct (f-g) hfg
  obtain ⟨Z,hZ,hS⟩ := chargedB02FreshTuple (n+1) (Finset.univ.image z)
  have hcross : ∀ i j,z i≠Z j := by
    intro i j he
    exact hS j (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)
  have hfac := chargedB02QHNumericFactor_nonzero κ hκ n h z Z hz hZ hcross
  have hvf := congrArg (fun P=>MvPolynomial.eval Z (chargedB02PairReadout n h z P)) hf
  dsimp only at hvf
  rw [chargedB02QHProjection_readout_nonempty κ n h z hz Z f,
    chargedB02QHProjection_readout_nonempty κ n h z hz Z g] at hvf
  have he := mul_left_cancel₀ hfac hvf
  apply hv
  have hs : chargedB02HighCombination (f-g)=chargedB02HighCombination f-chargedB02HighCombination g := by
    simp only [chargedB02HighCombination,Pi.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib]
  rw [hs,map_sub,he,sub_self]

end FQHEResearch

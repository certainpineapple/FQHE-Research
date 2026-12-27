import FQHEResearch.ChargedB01PowerDoubleCopyRows
import FQHEResearch.ChargedDoubleCopyComponent

namespace FQHEResearch
open Polynomial
open scoped BigOperators

private noncomputable def chargedXCopy {n : ℕ} :
    MvPolynomial (Fin (n+1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ :=
  MvPolynomial.rename (fun i : Fin (n+1)=>(chargedDoubleSlot (n+1) i 0 : Fin (chargedDoubleDim n+1+1)))

noncomputable def chargedPowerComponentBridgeLinear {n : ℕ} (κ c₀ : ℂ) (W N : ℂ[X])
    (ε : Fin (n+1)→Fin 2) (H : MvPolynomial (Fin (n+1)) ℂ) :
    MvPolynomial (Fin (n+1)) ℂ→ₗ[ℂ]MvPolynomial (Fin (n+1)) ℂ where
  toFun P := MvPolynomial.rename (chargedDoubleDiag (n+1))
    (chargedPowerResidueRows κ c₀ W N ε (List.finRange (n+1))
      (chargedXCopy P*chargedYCopy H))
  map_add' P Q := by
    simp only [map_add,add_mul,chargedPowerResidueRows_add]
  map_smul' c P := by
    have hc : chargedXCopy (n:=n) (MvPolynomial.C c)=MvPolynomial.C c := by simp [chargedXCopy]
    simp only [Algebra.smul_def,RingHom.id_apply,MvPolynomial.algebraMap_eq,map_mul,hc,MvPolynomial.rename_C,mul_assoc,chargedPowerResidueRows_C_mul]
    rw [chargedPowerResidueRows_C_mul,map_mul,MvPolynomial.rename_C]

theorem chargedPowerComponentBridge_monomial {a n : ℕ} (κ c₀ : ℂ) (W N : ℂ[X])
    (u : Fin (n+1)→Fin 2 × Fin a) (c : ℂ) (H : MvPolynomial (Fin (n+1)) ℂ) :
    chargedPowerComponentBridgeLinear κ c₀ W N (fun i=>(u i).1) H
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i=>(u i).2.val)) c)=
      MvPolynomial.C c*chargedPowerClearedRowsApply κ c₀ W N u (List.finRange (n+1)) H := by
  classical
  change chargedPowerComponentBridgeLinear κ c₀ W N (fun i=>(u i).1) H
    (MvPolynomial.monomial (chargedExponentVector (fun i=>(u i).2.val)) c)=_
  rw [←chargedExponentMonomial (fun i=>(u i).2.val) c]
  change MvPolynomial.rename (chargedDoubleDiag (n+1))
    (chargedPowerResidueRows κ c₀ W N (fun i=>(u i).1) (List.finRange (n+1))
      (chargedXCopy (MvPolynomial.C c*∏ i : Fin (n+1),(MvPolynomial.X i : MvPolynomial (Fin (n+1)) ℂ)^(u i).2.val)*chargedYCopy H)) = _
  simp only [chargedXCopy,map_mul,map_prod,map_pow,MvPolynomial.rename_X,MvPolynomial.rename_C,mul_assoc,
    chargedPowerResidueRows_C_mul]
  have hS : (List.finRange (n+1)).toFinset=Finset.univ := by ext i; simp
  have he : (∏ i : Fin (n+1),(MvPolynomial.X (chargedDoubleSlot (n+1) i 0 : Fin (chargedDoubleDim n+1+1)) : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ)^(u i).2.val)=
      chargedCopyPower (fun i=>(u i).2.val) (List.finRange (n+1)).toFinset := by
    rw [chargedCopyPower,hS]
  rw [he,chargedPowerResidueRows_C_mul,map_mul,MvPolynomial.rename_C,chargedPowerDoubleCopy_rows_bridge κ c₀ W N u _ (List.nodup_finRange _) H]

theorem chargedPowerComponentBridge_sum {a n : ℕ} (κ c₀ : ℂ) (W N : ℂ[X])
    (Q : (Fin (n+1)→Fin 2 × Fin a)→ℂ) (H : MvPolynomial (Fin (n+1)) ℂ) :
    (∑ ε : Fin (n+1)→Fin 2,
      chargedPowerComponentBridgeLinear κ c₀ W N ε H (chargedComponentMvPolynomial Q ε)) =
      ∑ u : Fin (n+1)→Fin 2 × Fin a,
        (MvPolynomial.C (Q u)*chargedPowerClearedRowsApply κ c₀ W N u (List.finRange (n+1)) H) := by
  classical
  simp only [chargedComponentMvPolynomial,map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.sum_eq_single (fun i=>(u i).1)]
  · simpa only [if_pos (fun _=>rfl),forall_const,if_true] using chargedPowerComponentBridge_monomial κ c₀ W N u (Q u) H
  · intro ε hε hne
    have hf : ¬∀ i,(u i).1=ε i := by
      intro h
      apply hne
      exact (funext h).symm
    simp [hf]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Literal physical cleared projection on W quotient components ΔR equals Eq202 numerator. -/
theorem chargedPowerClearedPhysical_eq_residue {a n : ℕ} (power : ℕ) (κ c₀ : ℂ) (W N : ℂ[X])
    (Q : (Fin (n+1)→Fin 2 × Fin a)→ℂ)
    (R : (Fin (n+1)→Fin 2)→MvPolynomial (Fin (n+1)) ℂ)
    (hQ : ∀ ε, chargedComponentMvPolynomial Q ε=chargedVandermonde*R ε) :
    (∑ u : Fin (n+1)→Fin 2 × Fin a, MvPolynomial.C (Q u)*
      chargedPowerClearedRowsApply κ c₀ W N u (List.finRange (n+1))
        ((chargedVandermonde : MvPolynomial (Fin (n+1)) ℂ)^power)) =
      chargedPowerClearedResidueProjection power κ c₀ W N R := by
  rw [←chargedPowerComponentBridge_sum κ c₀ W N]
  simp only [hQ,chargedPowerClearedResidueProjection]
  apply Finset.sum_congr rfl
  intro ε hε
  change MvPolynomial.rename (chargedDoubleDiag (n+1))
    (chargedPowerResidueRows κ c₀ W N ε (List.finRange (n+1))
      (chargedXCopy (chargedVandermonde*R ε)*chargedYCopy (chargedVandermonde^power))) = _
  simp only [chargedPowerResidueInput,chargedXCopy,chargedYCopy,map_pow]
  rfl

end FQHEResearch

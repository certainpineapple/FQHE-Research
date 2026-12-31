import FQHEResearch.ChargedB09OrbitalRotation
import FQHEResearch.JainK01Alternant

/-! Bind the actual finite sphere-projected Slater to the existing
JainK01 coefficient-array Slater for arbitrary one-particle matrices.
The high-output zero extension is checked, not assumed. -/
namespace FQHEResearch.ChargedB09
open MvPolynomial JainK01Tensor
open JainA05RowPermutation JainA08Orbit

theorem unbounded_slater_expansion (W : Fin 8 → Operator) (x : Exp 7) :
    JainK01Alternant.slater (extendOp ∘ W) (JainA02PhysicalDelta.Delta 7 ^ 2) x =
    ∑ π : chargedPowerCopies 2 8, ∑ σ : Equiv.Perm (Fin 8),
      chargedPowerCopySign π * (((Equiv.Perm.sign σ : ℤ):ℂ) *
        ∏ i, extendOp (W (σ i)) (Promotion.input (p:=2) (q:=7) π i).val (x i)) := by
  rw [← charged_eq_Delta]
  unfold JainK01Alternant.slater
  rw [chargedVandermonde_power_expansion 2 8]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,Finset.mul_sum,
    chargedExponentMonomial,apply_monomial,Function.comp_apply,character,pow_one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro π _
  apply Finset.sum_congr rfl
  intro σ _
  have he (i : Fin 8) : chargedExponentVector (chargedPowerInputExponent π) i =
      (Promotion.input (p:=2) (q:=7) π i).val :=
    congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (chargedPowerInputExponent π)) i
  simp only [he]
  ring

theorem slater_K01_coordinates (W : Fin 8 → Operator) :
    JainK01Tensor.coordinates 7 (Promotion.slater (q:=7) (m:=3) 2 W) =
      JainK01Alternant.slater (extendOp ∘ W) (JainA02PhysicalDelta.Delta 7 ^ 2) := by
  classical
  funext x
  rw [unbounded_slater_expansion]
  change MvPolynomial.coeff (exponent x) (Promotion.slater (q:=7) (m:=3) 2 W) = _
  by_cases hx : ∀ i, x i < 18
  · let e : Fin 8 → Fin 18 := fun i => ⟨x i,hx i⟩
    change MvPolynomial.coeff (chargedExponentVector (fun i => (e i).val))
      (Promotion.slater (q:=7) (m:=3) 2 W) = _
    rw [literal_coeff,literal_expansion]
    apply Finset.sum_congr rfl
    intro π _
    apply Finset.sum_congr rfl
    intro σ _
    have hp : (∏ i : Fin 8, W (σ i) (Promotion.input (p:=2) (q:=7) π i) (e i)) =
        ∏ i : Fin 8, extendOp (W (σ i)) (Promotion.input (p:=2) (q:=7) π i).val (x i) := by
      apply Finset.prod_congr rfl
      intro i _
      unfold extendOp
      rw [dif_pos (Promotion.input (p:=2) (q:=7) π i).isLt,dif_pos (hx i)]
    rw [hp]
  · push_neg at hx
    obtain ⟨j,hj⟩ := hx
    have hleft : MvPolynomial.coeff (exponent x) (Promotion.slater (q:=7) (m:=3) 2 W) = 0 := by
      unfold Promotion.slater
      rw [MvPolynomial.coeff_sum]
      apply Finset.sum_eq_zero
      intro e _
      rw [MvPolynomial.coeff_monomial]
      have hne : chargedExponentVector (fun i => (e i).val) ≠ exponent x := by
        intro h
        have hh : (e j).val = x j :=
          congrArg (fun d : Fin 8 →₀ ℕ => d j) h
        have hb := (e j).isLt
        omega
      simp [hne,Ne.symm hne]
    rw [hleft]
    symm
    apply Finset.sum_eq_zero
    intro π _
    apply Finset.sum_eq_zero
    intro σ _
    have hp : (∏ i, extendOp (W (σ i)) (Promotion.input (p:=2) (q:=7) π i).val (x i)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [extendOp,show ¬ x j < 18 by omega]
    rw [hp,mul_zero,mul_zero]

end FQHEResearch.ChargedB09

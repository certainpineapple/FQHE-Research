import FQHEResearch.ChargedB02QPPhysicalQuadraticBridge

namespace FQHEResearch
open Polynomial JainSphereChart JainSphereProjectionActual

/-- Actual coefficient of the quadratic-conjugate input in ANY
allowed LLL output basis. The total holomorphic degree is D+2. -/
noncomputable def chargedQPQuadraticBasisCoeff (D k b : ℕ) (j : Fin (D+1)) : ℂ :=
  projectedCoeff (D-j.val) j.val
    (fun x φ=>star (hol (2-b) b x φ)*hol (D+2-k) k x φ)

noncomputable def chargedQPQuadraticDen (D : ℕ) : ℂ :=
  ((D:ℂ)+2)*((D:ℂ)+3)

theorem chargedQPQuadraticBasis_offdiag (D k b : ℕ) (j : Fin (D+1))
    (h : j.val+b≠k) : chargedQPQuadraticBasisCoeff D k b j=0 := by
  unfold chargedQPQuadraticBasisCoeff projectedCoeff
  have hz : chartInner (hol (D-j.val) j.val)
      (fun x φ=>star (hol (2-b) b x φ)*hol (D+2-k) k x φ)=0 := by
    simp_rw [hol,chartMode_conj,chartMode_mul]
    apply modeInner_offdiag
    intro he
    apply h
    omega
  rw [hz,zero_div]

theorem chargedQPQuadraticDen_ne (D : ℕ) : chargedQPQuadraticDen D≠0 := by
  unfold chargedQPQuadraticDen
  exact_mod_cast (show ((D:ℝ)+2)*((D:ℝ)+3)≠0 by positivity)

theorem chargedQPQuadraticBasis_UU (D k : ℕ) (hk : k≤D+2) (j : Fin (D+1)) :
    chargedQPQuadraticDen D*chargedQPQuadraticBasisCoeff D k 0 j=
      (chargedQPAffineUU ((D+2:ℕ):ℂ) (X^k)).coeff j.val := by
  have hj : j.val≤D := Nat.le_of_lt_succ j.isLt
  by_cases h : j.val=k
  · subst k
    have hr : D+2-j.val=D-j.val+2 := by omega
    have hD : D+2=(D-j.val)+j.val+2 := by omega
    have hden : chargedQPSphereDen (D-j.val) j.val=chargedQPQuadraticDen D := by
      unfold chargedQPSphereDen chargedQPQuadraticDen
      rw [Nat.cast_sub hj]
      ring
    have he := chargedQPPhysicalUU_scaled (D-j.val) j.val
    rw [←hD,hden] at he
    have hc := congrArg (fun p : ℂ[X]=>p.coeff j.val) he
    simp only [coeff_C_mul,coeff_X_pow,if_pos rfl,mul_one] at hc
    simpa [chargedQPQuadraticBasisCoeff,hr] using hc.symm
  · rw [chargedQPQuadraticBasis_offdiag _ _ _ _ (by simpa using h),mul_zero,
        chargedQPAffineUU_monomial]
    simp only [coeff_C_mul,coeff_X_pow,if_neg h,if_neg (Ne.symm h),mul_zero]

theorem chargedQPQuadraticBasis_UV (D k : ℕ) (hk : k≤D+2) (j : Fin (D+1)) :
    chargedQPQuadraticDen D*chargedQPQuadraticBasisCoeff D k 1 j=
      (chargedQPAffineUV ((D+2:ℕ):ℂ) (X^k)).coeff j.val := by
  have hj : j.val≤D := Nat.le_of_lt_succ j.isLt
  by_cases h : j.val+1=k
  · subst k
    have hr : D+2-(j.val+1)=D-j.val+1 := by omega
    have hD : D+2=(D-j.val)+j.val+2 := by omega
    have hden : chargedQPSphereDen (D-j.val) j.val=chargedQPQuadraticDen D := by
      unfold chargedQPSphereDen chargedQPQuadraticDen
      rw [Nat.cast_sub hj]
      ring
    have he := chargedQPPhysicalUV_scaled (D-j.val) j.val
    rw [←hD,hden] at he
    have hc := congrArg (fun p : ℂ[X]=>p.coeff j.val) he
    simp only [coeff_C_mul,coeff_X_pow,if_pos rfl,mul_one] at hc
    simpa [chargedQPQuadraticBasisCoeff,hr] using hc.symm
  · rw [chargedQPQuadraticBasis_offdiag _ _ _ _ h,mul_zero,chargedQPAffineUV_monomial]
    by_cases hk0 : k=0
    · subst k; simp
    · have hne : j.val≠k-1 := by omega
      simp only [coeff_C_mul,coeff_X_pow,if_neg hne,if_neg (Ne.symm hne),mul_zero]

theorem chargedQPQuadraticBasis_VV (D k : ℕ) (hk : k≤D+2) (j : Fin (D+1)) :
    chargedQPQuadraticDen D*chargedQPQuadraticBasisCoeff D k 2 j=
      (chargedQPAffineVV (X^k)).coeff j.val := by
  have hj : j.val≤D := Nat.le_of_lt_succ j.isLt
  by_cases h : j.val+2=k
  · subst k
    have hr : D+2-(j.val+2)=D-j.val := by omega
    have hden : chargedQPSphereDen (D-j.val) j.val=chargedQPQuadraticDen D := by
      unfold chargedQPSphereDen chargedQPQuadraticDen
      rw [Nat.cast_sub hj]
      ring
    have he := chargedQPPhysicalVV_scaled (D-j.val) j.val
    rw [hden] at he
    have hc := congrArg (fun p : ℂ[X]=>p.coeff j.val) he
    simp only [coeff_C_mul,coeff_X_pow,if_pos rfl,mul_one] at hc
    simpa [chargedQPQuadraticBasisCoeff,hr] using hc.symm
  · rw [chargedQPQuadraticBasis_offdiag _ _ _ _ h,mul_zero,chargedQPAffineVV_monomial]
    by_cases hk0 : k=0
    · subst k; simp
    by_cases hk1 : k=1
    · subst k; simp
    have hne : j.val≠k-2 := by omega
    simp only [coeff_C_mul,coeff_X_pow,if_neg hne,if_neg (Ne.symm hne),mul_zero]

end FQHEResearch

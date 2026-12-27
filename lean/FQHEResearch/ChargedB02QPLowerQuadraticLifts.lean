import FQHEResearch.ChargedB02QPEq6BasisEquivalence
import FQHEResearch.ChargedB02QPQuadraticPhysicalCoeff

namespace FQHEResearch
open Polynomial

/-- Every genuine lower Eq5 row is realized by the literal first
conjugate components u,v, with the correct derivative normalization,
not the auxiliary pair-coordinate A/B parametrization. -/
theorem chargedQPLowerPhysicalRow_exists (P m : ℕ) (A B : ℂ[X])
    (hA : chargedCoeffBound (m+2) A) (hB : chargedCoeffBound (m+3) B)
    (ht : A.coeff (m+1)=-(P:ℂ)*B.coeff (m+2)) :
    ∃ u v : ℂ[X],chargedCoeffBound (m+2) u ∧ chargedCoeffBound (m+2) v ∧
      C ((P+m+1:ℕ):ℂ)*u-X*u.derivative+v.derivative=A ∧ v-X*u=B := by
  let M : ℂ := ((P+m+2:ℕ):ℂ)
  have hM : M≠0 := by dsimp only [M]; exact_mod_cast (by omega : P+m+2≠0)
  let u := C M⁻¹*(A-B.derivative)
  let v := B+X*u
  have hu : chargedCoeffBound (m+2) u := by
    intro i hi
    simp only [u,coeff_C_mul,coeff_sub,coeff_derivative,hA i hi,hB (i+1) (by omega),zero_mul,
      sub_zero,mul_zero]
  have huTop : u.coeff (m+1)=-B.coeff (m+2) := by
    simp only [u,coeff_C_mul,coeff_sub,coeff_derivative,ht]
    have hcast : ((m+1:ℕ):ℂ)+1=(m:ℂ)+2 := by push_cast; ring
    rw [hcast]
    have hc : M=(P:ℂ)+(m:ℂ)+2 := by dsimp only [M]; push_cast; ring
    rw [show -(P:ℂ)*B.coeff (m+2)-B.coeff (m+1+1)*((m:ℂ)+2)=
      -M*B.coeff (m+2) by rw [hc]; ring]
    field_simp [hM]
    ring
  have hv : chargedCoeffBound (m+2) v := by
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
      simp only [v,coeff_add,coeff_X_mul]
      by_cases he : i=m+1
      · subst i; rw [huTop]; ring
      · rw [hB (i+1) (by omega),hu i (by omega),zero_add]
  refine ⟨u,v,hu,hv,?_,?_⟩
  · have he : C M*u=A-B.derivative := by
      dsimp only [u]
      rw [←mul_assoc,←map_mul,mul_inv_cancel₀ hM,map_one,one_mul]
    dsimp only [v]
    simp only [derivative_add,derivative_mul,derivative_X,one_mul]
    have hc : C ((P+m+1:ℕ):ℂ)+1=C M := by
      rw [show (1 : ℂ[X])=C (1:ℂ) from (map_one (C : ℂ→+*ℂ[X])).symm,←map_add]
      congr 1
      dsimp only [M]
      push_cast
      ring
    calc
      _ = (C ((P+m+1:ℕ):ℂ)+1)*u+B.derivative := by ring
      _ = _ := by rw [hc,he]; ring
  · dsimp only [v]; ring

/-- Rescale the true lower components by the common norm-embedding
factor D+3 so the same quadratic denominator applies to ALL shells. -/
theorem chargedQPLowerQuadraticRow_exists (P m : ℕ) (A B : ℂ[X])
    (hA : chargedCoeffBound (m+2) A) (hB : chargedCoeffBound (m+3) B)
    (ht : A.coeff (m+1)=-(P:ℂ)*B.coeff (m+2)) :
    ∃ F0 F1 F2 : ℂ[X],chargedCoeffBound (m+3) F0 ∧
      chargedCoeffBound (m+3) F1 ∧ chargedCoeffBound (m+3) F2 ∧
      chargedQPSecondPhysicalA ((P+m+2:ℕ):ℂ) F0 F1 F2=A ∧
      chargedQPSecondPhysicalB ((P+m+2:ℕ):ℂ) F0 F1 F2=B ∧
      chargedB02HighestC F0 F1 F2=0 := by
  obtain ⟨u,v,hu,hv,hAu,hBu⟩ := chargedQPLowerPhysicalRow_exists P m A B hA hB ht
  let M : ℂ := ((P+m+2:ℕ):ℂ)
  have hM : M+1≠0 := by
    dsimp only [M]
    exact_mod_cast (by omega : P+m+2+1≠0)
  let a := (M+1)⁻¹
  let U := C a*u
  let V := C a*v
  have hU : chargedCoeffBound (m+2) U := by
    intro i hi; simp only [U,coeff_C_mul,hu i hi,mul_zero]
  have hV : chargedCoeffBound (m+2) V := by
    intro i hi; simp only [V,coeff_C_mul,hv i hi,mul_zero]
  have hX (p : ℂ[X]) (hp : chargedCoeffBound (m+2) p) : chargedCoeffBound (m+3) (X*p) := by
    intro i hi
    cases i with
    | zero => omega
    | succ i => rw [coeff_X_mul,hp i (by omega)]
  refine ⟨U,V+X*U,X*V,?_,?_,hX V hV,?_,?_,?_⟩
  · intro i hi; exact hU i (by omega)
  · intro i hi; rw [coeff_add,hV i (by omega),hX U hU i hi,zero_add]
  · have h := (chargedQPSecondPhysical_kernel_row M U V).1
    change chargedQPSecondPhysicalA M U (V+X*U) (X*V)=A
    rw [h]
    have hcast : M-1=((P+m+1:ℕ):ℂ) := by dsimp only [M]; push_cast; ring
    rw [hcast]
    have he : C (M+1)*C a=1 := by rw [←map_mul]; simp [a,hM]
    dsimp only [U,V]
    simp only [derivative_C_mul]
    calc
      _ = (C (M+1)*C a)*(C ((P+m+1:ℕ):ℂ)*u-X*u.derivative+v.derivative) := by ring
      _ = _ := by rw [he,one_mul,hAu]
  · have h := (chargedQPSecondPhysical_kernel_row M U V).2.1
    change chargedQPSecondPhysicalB M U (V+X*U) (X*V)=B
    rw [h]
    have he : C (M+1)*C a=1 := by rw [←map_mul]; simp [a,hM]
    dsimp only [U,V]
    calc
      _ = (C (M+1)*C a)*(v-X*u) := by ring
      _ = _ := by rw [he,one_mul,hBu]
  · exact (chargedQPSecondPhysical_kernel_row M U V).2.2

end FQHEResearch

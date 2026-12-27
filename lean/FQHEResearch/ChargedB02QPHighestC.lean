import FQHEResearch.ChargedRowCoordinates

namespace FQHEResearch
open Polynomial

/-- Original L117, highest second derivative coefficient in affine chart. -/
noncomputable def chargedB02HighestC (F0 F1 F2 : ℂ[X]) : ℂ[X] :=
  X*(X*F0)-X*F1+F2

theorem chargedB02HighestC_bound (k : ℕ) (F0 F1 F2 : ℂ[X])
    (h0 : chargedCoeffBound (k+1) F0) (h1 : chargedCoeffBound (k+1) F1)
    (h2 : chargedCoeffBound (k+1) F2) :
    chargedCoeffBound (k+3) (chargedB02HighestC F0 F1 F2) := by
  intro i hi
  cases i with
  | zero => omega
  | succ i =>
    cases i with
    | zero => omega
    | succ i =>
      simp only [chargedB02HighestC,coeff_add,coeff_sub,coeff_X_mul]
      rw [h0 i (by omega),h1 (i+1) (by omega),h2 (i+1+1) (by omega)]
      ring

/-- Exact kernel of the highest-derivative map: multiplication by
u*ubar+v*vbar on the original two-conjugate-component row.  The
coefficient bounds on u,v are one smaller, rather than assumed. -/
theorem chargedB02HighestC_kernel (k : ℕ) (F0 F1 F2 : ℂ[X])
    (h0 : chargedCoeffBound (k+1) F0) (h1 : chargedCoeffBound (k+1) F1)
    (h2 : chargedCoeffBound (k+1) F2) :
    chargedB02HighestC F0 F1 F2=0 ↔
      ∃ u v : ℂ[X],chargedCoeffBound k u ∧ chargedCoeffBound k v ∧
        F0=u ∧ F1=v+X*u ∧ F2=X*v := by
  constructor
  · intro hC
    let u := F0
    let v := F1-X*F0
    have hu : chargedCoeffBound k u := by
      intro i hi
      have he := congrArg (fun p : ℂ[X]=>p.coeff (i+1+1)) hC
      simp only [chargedB02HighestC,coeff_add,coeff_sub,coeff_X_mul,coeff_zero] at he
      rw [h1 (i+1) (by omega),h2 (i+1+1) (by omega),sub_zero,add_zero] at he
      exact he
    have hF2 : F2=X*v := by
      dsimp only [v]
      unfold chargedB02HighestC at hC
      calc
        F2 = (X*(X*F0)-X*F1+F2) + X*(F1-X*F0) := by ring
        _ = _ := by rw [hC,zero_add]
    have hv : chargedCoeffBound k v := by
      intro i hi
      have he := h2 (i+1) (by omega)
      rw [hF2,coeff_X_mul] at he
      exact he
    refine ⟨u,v,hu,hv,rfl,?_,hF2⟩
    dsimp only [u,v]
    ring
  · rintro ⟨u,v,hu,hv,rfl,rfl,rfl⟩
    unfold chargedB02HighestC
    ring

private theorem chargedB02HighestC_Xshift (c : ℂ) (e : ℕ) :
    X*(X*(C c*X^e))=C c*X^(e+2) := by
  rw [pow_add]
  ring

/-- Every degree ≤m+4 coefficient is realized by the three bounded
affine row components (k=m+2).  Only the two highest monomials are
placed in F0; all lower monomials are placed in F2. -/
theorem chargedB02HighestC_surjective (k : ℕ) (hk : 1≤k) (p : ℂ[X])
    (hp : chargedCoeffBound (k+3) p) :
    ∃ F0 F1 F2 : ℂ[X],
      chargedCoeffBound (k+1) F0 ∧ chargedCoeffBound (k+1) F1 ∧
      chargedCoeffBound (k+1) F2 ∧ chargedB02HighestC F0 F1 F2=p := by
  let F0 : ℂ[X] := C (p.coeff (k+2))*X^k+C (p.coeff (k+1))*X^(k-1)
  let F2 : ℂ[X] := p-X*(X*F0)
  have h0 : chargedCoeffBound (k+1) F0 := by
    intro i hi
    have h1 : i≠k := by omega
    have h2 : i≠k-1 := by omega
    simp [F0,coeff_add,coeff_C_mul,coeff_X_pow,h1,h2,Ne.symm h1,Ne.symm h2]
  have hs : X*(X*F0)=C (p.coeff (k+2))*X^(k+2)+C (p.coeff (k+1))*X^(k+1) := by
    dsimp only [F0]
    rw [mul_add,mul_add,chargedB02HighestC_Xshift,chargedB02HighestC_Xshift,
      show k-1+2=k+1 by omega]
  have h2 : chargedCoeffBound (k+1) F2 := by
    intro i hi
    dsimp only [F2]
    rw [hs]
    simp only [coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow]
    by_cases h1 : i=k+1
    · subst i
      have hne : k+1≠k+2 := by omega
      simp [hne,Ne.symm hne]
    · by_cases h2 : i=k+2
      · subst i
        have hne : k+1≠k+2 := by omega
        simp [hne,Ne.symm hne]
      · have h3 : k+3≤i := by omega
        simp [h1,h2,Ne.symm h1,Ne.symm h2,hp i h3]
  refine ⟨F0,0,F2,h0,?_,h2,?_⟩
  · intro i hi; simp
  · unfold chargedB02HighestC
    dsimp only [F2]
    ring

end FQHEResearch

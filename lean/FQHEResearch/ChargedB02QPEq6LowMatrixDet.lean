import FQHEResearch.ChargedB02QPLowSecondBlockDet

namespace FQHEResearch
open Polynomial Matrix
open scoped BigOperators

/-- The lower-shell Eq6 basis, in order B-mononomials first, then
A-monomials and minus the physical boundary row at the last slot. -/
noncomputable def chargedQPEq6LowA (n : ℕ) (P : ℂ) :
    Fin (n+1) ⊕ Fin (n+1)→ℂ[X]
  | Sum.inl _=>0
  | Sum.inr i=>if i=Fin.last n then -C P*X^n else X^i.val

noncomputable def chargedQPEq6LowB (n : ℕ) :
    Fin (n+1) ⊕ Fin (n+1)→ℂ[X]
  | Sum.inl i=>X^i.val
  | Sum.inr i=>if i=Fin.last n then X^(n+1) else 0

/-- Original low numeric row matrix in the exact Eq6 basis, with
B evaluations first and A+bB′ evaluations second. -/
noncomputable def chargedQPEq6LowMatrix (n : ℕ) (P : ℂ)
    (z : Fin (n+1)→ℂ) (b : ℂ→ℝ) :
    Matrix (Fin (n+1) ⊕ Fin (n+1)) (Fin (n+1) ⊕ Fin (n+1)) ℂ :=
  fun i j=>match j with
    | Sum.inl k=>(chargedQPEq6LowB n i).eval (z k)
    | Sum.inr k=>(chargedQPEq6LowA n P i).eval (z k)+
      (b (z k):ℂ)*(chargedQPEq6LowB n i).derivative.eval (z k)

/-- Coefficients of the monic W below its leading term give the exact
row correction W−X^c. -/
theorem chargedQPBoundaryCorrection_reconstruct (n : ℕ) (S : Finset ℂ)
    (hc : S.card=n+1) :
    chargedCoefficientPolynomial (fun i : Fin (n+1)=>
      (chargedCenterProduct S-X^(n+1)).coeff i.val)=chargedCenterProduct S-X^(n+1) := by
  apply chargedCoefficientPolynomial_reconstruct_bound (by omega)
  intro i hi
  rw [coeff_sub,coeff_X_pow]
  by_cases he : i=n+1
  · subst i
    have hh := chargedB02CenterProduct_top S
    rw [hc] at hh
    rw [hh,if_pos rfl,sub_self]
  · have hd : (chargedCenterProduct S).natDegree < i := by
      rw [chargedCenterProduct_natDegree,hc]
      omega
    rw [coeff_eq_zero_of_natDegree_lt hd,if_neg he,sub_zero]

theorem chargedQPCoeffPolynomial_derivative_eval {c : ℕ} (x : Fin c→ℂ) (w : ℂ) :
    (chargedCoefficientPolynomial x).derivative.eval w=
      ∑ i,x i*(X^i.val : ℂ[X]).derivative.eval w := by
  classical
  unfold chargedCoefficientPolynomial
  have h (S : Finset (Fin c)) :
      (∑ i∈S,C (x i)*X^i.val).derivative.eval w=
        ∑ i∈S,x i*(X^i.val : ℂ[X]).derivative.eval w := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,derivative_add,eval_add,
        derivative_C_mul,eval_mul,eval_C,ih]
  exact h Finset.univ

/-- Actual row elimination replaces the boundary B=X^c by B=W.
This proves the full original low determinant (sum b−P) Δ²,
without assuming the coefficient relation or an invertible matrix. -/
theorem chargedQPEq6LowMatrix_det (n : ℕ) (P : ℂ)
    (z : Fin (n+1)→ℂ) (hz : Function.Injective z) (b : ℂ→ℝ) :
    (chargedQPEq6LowMatrix n P z b).det=
      ((∑ w∈Finset.univ.image z,(b w:ℂ))-P)*(Matrix.vandermonde z).det^2 := by
  classical
  let S := Finset.univ.image z
  have hc : S.card=n+1 := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hz,Finset.card_univ,Fintype.card_fin]
  let W := chargedCenterProduct S
  let R := W-X^(n+1)
  let V : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := (Matrix.vandermonde z).transpose
  let D : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
    fun i j=>(b (z j):ℂ)*(X^i.val : ℂ[X]).derivative.eval (z j)
  let E : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
    fun i j=>if i=Fin.last n then (z j)^(n+1) else 0
  let G : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := fun i j=>
    if i=Fin.last n then -P*(z j)^n+(b (z j):ℂ)*(X^(n+1) : ℂ[X]).derivative.eval (z j)
    else (z j)^i.val
  let K : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
    fun i j=>if i=Fin.last n then R.coeff j.val else 0
  let Q := chargedQPLastEvalMatrix n (-C P*X^n+chargedPoleNumerator S b) z
  have hM : chargedQPEq6LowMatrix n P z b=Matrix.fromBlocks V D E G := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [chargedQPEq6LowMatrix,chargedQPEq6LowB,V,Matrix.vandermonde_apply]
      | inr j => simp [chargedQPEq6LowMatrix,chargedQPEq6LowA,chargedQPEq6LowB,D]
    | inr i =>
      cases j with
      | inl j =>
        by_cases hi : i=Fin.last n <;> simp [chargedQPEq6LowMatrix,chargedQPEq6LowB,E,hi]
      | inr j =>
        by_cases hi : i=Fin.last n <;>
          simp [chargedQPEq6LowMatrix,chargedQPEq6LowA,chargedQPEq6LowB,G,hi]
  have hR := chargedQPBoundaryCorrection_reconstruct n S hc
  change chargedCoefficientPolynomial (fun i : Fin (n+1)=>R.coeff i.val)=R at hR
  have hEval (j : Fin (n+1)) :
      (∑ i : Fin (n+1),R.coeff i.val*(z j)^i.val) = -(z j)^(n+1) := by
    rw [←chargedQPCoeffPolynomial_eval,hR]
    have hj : z j∈S := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    simp only [R,W,eval_sub,eval_pow,eval_X,chargedCenterProduct_eval_eq_zero S (z j) hj,zero_sub]
  have hDeriv (j : Fin (n+1)) :
      (∑ i : Fin (n+1),R.coeff i.val*(X^i.val : ℂ[X]).derivative.eval (z j)) =
        W.derivative.eval (z j)-(X^(n+1) : ℂ[X]).derivative.eval (z j) := by
    rw [←chargedQPCoeffPolynomial_derivative_eval,hR]
    simp only [R,derivative_sub,eval_sub]
  have hEV : E+K*V=0 := by
    ext i j
    by_cases hi : i=Fin.last n
    · simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.zero_apply,E,K,V,hi,if_true,
        Matrix.transpose_apply,Matrix.vandermonde_apply,hEval]
      ring
    · simp [Matrix.add_apply,Matrix.mul_apply,E,K,hi]
  have hGD : G+K*D=Q := by
    ext i j
    by_cases hi : i=Fin.last n
    · have hj : z j∈S := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
      have hN : (chargedPoleNumerator S b).eval (z j)=(b (z j):ℂ)*W.derivative.eval (z j) := by
        rw [chargedPoleNumerator_eval S b (z j) hj]
        dsimp only [W]
        rw [chargedB02CenterProduct_derivative_eval S (z j) hj]
      simp only [Matrix.add_apply,Matrix.mul_apply,G,K,D,Q,chargedQPLastEvalMatrix,hi,if_true,
        eval_add,eval_mul,eval_neg,eval_C,eval_pow,eval_X,hN]
      have hd : (∑ i : Fin (n+1),R.coeff i.val*((b (z j):ℂ)*(X^i.val : ℂ[X]).derivative.eval (z j)))=
          (b (z j):ℂ)*(W.derivative.eval (z j)-(X^(n+1) : ℂ[X]).derivative.eval (z j)) := by
        rw [←hDeriv,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      rw [hd]
      ring
    · simp [Matrix.add_apply,Matrix.mul_apply,G,K,hi,Q,chargedQPLastEvalMatrix]
  let M := Matrix.fromBlocks V D E G
  let L : Matrix (Fin (n+1) ⊕ Fin (n+1)) (Fin (n+1) ⊕ Fin (n+1)) ℂ :=
    Matrix.fromBlocks 1 0 K 1
  have hLM : L*M=Matrix.fromBlocks V D 0 Q := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [L,M,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]
      | inr j => simp [L,M,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]
    | inr i =>
      cases j with
      | inl j =>
        simp [L,M,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]
        have hh := congrArg (fun N : Matrix (Fin (n+1)) (Fin (n+1)) ℂ=>N i j) hEV
        change E i j+(K*V) i j=0 at hh
        change (K*V) i j+E i j=0
        rw [add_comm,hh]
      | inr j =>
        simp [L,M,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]
        have hh := congrArg (fun N : Matrix (Fin (n+1)) (Fin (n+1)) ℂ=>N i j) hGD
        change G i j+(K*D) i j=Q i j at hh
        change (K*D) i j+G i j=Q i j
        rw [add_comm,hh]
  have hL : L.det=1 := by
    dsimp only [L]
    rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul]
  have hdet := congrArg Matrix.det hLM
  rw [Matrix.det_mul,hL,one_mul,Matrix.det_fromBlocks_zero₂₁] at hdet
  rw [hM]
  change M.det=_
  rw [hdet]
  have hQ : Q.det=((∑ w∈S,(b w:ℂ))-P)*(Matrix.vandermonde z).det :=
    chargedQPLowSecondBlock_det n P z hz b
  rw [hQ]
  dsimp only [V,S]
  rw [Matrix.det_transpose]
  ring

end FQHEResearch

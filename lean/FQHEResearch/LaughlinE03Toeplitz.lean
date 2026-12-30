import FQHEResearch.LaughlinE03Isotropic

/-! A triangular column operation converts polynomial rows to residues. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial Matrix

variable {R : Type*} [CommRing R]
open Sum

def sheet (s a : ℕ) (Z G : Polynomial R) : Fin s ⊕ Fin a → Polynomial R
  | inl i => opRow G i.val
  | inr j => X^j.val * Z

def table (s a : ℕ) (Z G : Polynomial R) : Matrix (Fin s ⊕ Fin a) (Fin s ⊕ Fin a) R :=
  Matrix.of fun i j => (sheet s a Z G i).coeff (finSumFinEquiv j).val

def col (s a : ℕ) (Z : Polynomial R) : Matrix (Fin s ⊕ Fin a) (Fin s ⊕ Fin a) R :=
  Matrix.of fun i j => match j with
    | inl k => residue s Z (X^(finSumFinEquiv i).val * X^(s-k.val))
    | inr l => if i = inr l then 1 else 0

variable {s a : ℕ} {Z G : Polynomial R} [Nontrivial R]

theorem col_det (hz : Full s Z) (a : ℕ) : (col s a Z).det = 1 := by
  let A : Matrix (Fin s) (Fin s) R := (col s a Z).submatrix inl inl
  let B : Matrix (Fin a) (Fin s) R := (col s a Z).submatrix inr inl
  have he : col s a Z = Matrix.fromBlocks A 0 B 1 := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · simp [col]
    · rfl
    · simp [col, Matrix.one_apply]
  rw [he, det_fromBlocks_zero₁₂, det_one, mul_one, det_of_lowerTriangular]
  · apply Finset.prod_eq_one
    intro i _
    change residue s Z (X^i.val * X^(s-i.val)) = 1
    rw [← pow_add, Nat.add_sub_of_le i.isLt.le, residue_top hz]
  · intro i j h
    change i < j at h
    change residue s Z (X^i.val * X^(s-j.val)) = 0
    rw [← pow_add]
    exact residue_zero hz _ ((natDegree_X_pow_le _).trans_lt (by omega))

omit [Nontrivial R] in
theorem table_left (hz : Full s Z) (hg : G.natDegree ≤ a)
    (i : Fin s ⊕ Fin a) (j : Fin s) :
    (table s a Z G * col s a Z) i (inl j) =
      residue s Z (sheet s a Z G i * X^(s-j.val)) := by
  have hd : (sheet s a Z G i).natDegree < s+a := by
    rcases i with i|i
    · exact (opRow_deg hg i.val).trans_lt (by omega)
    · exact (deg_shift i.val hz.deg).trans_lt (by omega)
  rw [Matrix.mul_apply]
  let p := sheet s a Z G i
  let L := residue s Z
  calc
    _ = ∑ k : Fin (s+a), p.coeff k.val * L (X^k.val * X^(s-j.val)) :=
      Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl)
    _ = L (p * X^(s-j.val)) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => p.coeff k * L (X^k * X^(s-j.val)))]
      conv_rhs => rw [p.as_sum_range' (s+a) hd, Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul]

omit [Nontrivial R] in
theorem table_right (s a : ℕ) (Z G : Polynomial R) (i : Fin s ⊕ Fin a) (j : Fin a) :
    (table s a Z G * col s a Z) i (inr j) = table s a Z G i (inr j) := by
  rw [Matrix.mul_apply]
  simp [col]

theorem table_det (hz : Full s Z) (hg : G.natDegree ≤ a) :
    (table s a Z G).det = (mixedMat s Z G).det := by
  let B : Matrix (Fin s) (Fin a) R := (table s a Z G).submatrix inl inr
  let D : Matrix (Fin a) (Fin a) R := (table s a Z G).submatrix inr inr
  have hd : D.det = 1 := by
    rw [det_of_lowerTriangular]
    · apply Finset.prod_eq_one
      intro i _
      change (X^i.val * Z).coeff (s+i.val) = 1
      rw [coeff_X_pow_mul, hz.lead]
    · intro i j h
      change i < j at h
      exact coeff_eq_zero_of_natDegree_lt ((deg_shift i.val hz.deg).trans_lt
        (show i.val+s < s+j.val by omega))
  have he : table s a Z G * col s a Z = Matrix.fromBlocks (mixedMat s Z G) B 0 D := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · rw [table_left hz hg]; rfl
    · rw [table_right]; rfl
    · rw [table_left hz hg]
      change residue s Z (X^i.val * Z * X^(s-j.val)) = 0
      rw [mul_comm (X^i.val) Z, mul_assoc, residue_mul hz, ← pow_add, coeff_X_pow, if_neg (by omega)]
    · rw [table_right]; rfl
  have ht := congrArg Matrix.det he
  rw [det_mul, col_det hz, mul_one, det_fromBlocks_zero₂₁, hd, mul_one] at ht
  exact ht

end FQHEResearch.LaughlinE03
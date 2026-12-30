import FQHEResearch.LaughlinE05Symmetric

namespace FQHEResearch.LaughlinE05
open MvPolynomial Finset
open FQHEResearch.LaughlinE04 (P delta)
noncomputable section

variable {a : ℕ}

def cofactor (i : Fin (a+1)) : P (a+1) :=
  (-1)^(i.val+a) * rename i.succAbove (delta a)

def laplace (a p : ℕ) := ∑ i : Fin (a+1), cofactor i * X i ^ p

/-- Last-column expansion with the final exponent replaced by p. -/
theorem laplace_det (a p : ℕ) :
    laplace a p =
      ((Matrix.vandermonde (X : Fin (a+1) → P (a+1))).updateCol
        (Fin.last a) (fun i => X i ^ p)).det := by
  rw [Matrix.det_succ_column _ (Fin.last a)]
  apply sum_congr rfl
  intro i _
  let V := Matrix.vandermonde (X : Fin (a+1) → P (a+1))
  have he : ((V.updateCol (Fin.last a) (fun j => X j ^ p)).submatrix
      i.succAbove (Fin.last a).succAbove) =
      (rename (R := ℝ) i.succAbove).mapMatrix (Matrix.vandermonde (X : Fin a → P a)) := by
    ext1 j k
    simp [Matrix.vandermonde_apply,V]
  have hd : delta a = (Matrix.vandermonde (X : Fin a → P a)).det :=
    (Matrix.det_vandermonde _).symm
  rw [cofactor,hd,AlgHom.map_det,← he,Matrix.updateCol_self,Fin.val_last]
  ring

theorem laplace_base {p : ℕ} (hp : p ≤ a) :
    laplace a p = if p = a then delta (a+1) else 0 := by
  rw [laplace_det]
  split
  · subst p
    let V := Matrix.vandermonde (X : Fin (a+1) → P (a+1))
    have he : V.updateCol (Fin.last a) (fun j => X j ^ a) = V := by
      ext1 i j
      by_cases hj : j = Fin.last a
      · subst j; simp [V,Matrix.vandermonde_apply]
      · rw [Matrix.updateCol_ne hj]
    rw [he]
    exact Matrix.det_vandermonde _
  · rename_i hn
    let j : Fin (a+1) := ⟨p,by omega⟩
    have hj : j ≠ Fin.last a := by intro h; exact hn (congrArg Fin.val h)
    apply Matrix.det_zero_of_column_eq hj
    intro i
    rw [Matrix.updateCol_ne hj,Matrix.updateCol_self,Matrix.vandermonde_apply]

end
end FQHEResearch.LaughlinE05

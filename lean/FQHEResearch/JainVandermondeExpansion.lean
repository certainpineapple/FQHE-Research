import FQHEResearch.JainRowMonomialAction
import FQHEResearch.JainOrderedParticle
import Mathlib.LinearAlgebra.Vandermonde

open Matrix Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainVandermondeExpansion
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainRowMonomialAction

variable {R : Type*} [CommRing R]

abbrev Part (n : ℕ) := Fin n × Bool

noncomputable def orderedVanderR (n : ℕ) : MvPolynomial (Part n) R :=
  ∏ j : Fin (2*n),∏ i : Fin j.val,
    ((MvPolynomial.X (particleAt j) : MvPolynomial (Part n) R)-
      MvPolynomial.X (particleAt (Fin.castLE (Nat.le_of_lt j.isLt) i)))

/-- The actual ordered finite Vandermonde product is the
determinant of the standard Vandermonde matrix; no alternate
Jastrow definition. This uses the pinned Mathlib theorem. -/
theorem orderedVander_det (n : ℕ) :
    orderedVanderR (R:=R) n=
      (Matrix.vandermonde (fun i : Fin (2*n) =>
        (MvPolynomial.X (particleAt i) : MvPolynomial (Part n) R))).det := by
  classical
  rw [Matrix.det_vandermonde]
  unfold orderedVanderR
  have hI (j : Fin (2*n)) :
      (∏ i : Fin j.val,((MvPolynomial.X (particleAt j) : MvPolynomial (Part n) R)-
        MvPolynomial.X (particleAt (Fin.castLE (Nat.le_of_lt j.isLt) i))))=
      ∏ i ∈ Finset.Iio j,((MvPolynomial.X (particleAt j) : MvPolynomial (Part n) R)-
        MvPolynomial.X (particleAt i)) := by
    let e : Fin j.val ≃ {i : Fin (2*n) // i<j} :=
      ⟨fun i => ⟨Fin.castLE (Nat.le_of_lt j.isLt) i,i.isLt⟩,
       fun i => ⟨i.val.val,i.prop⟩,
       by intro i; apply Fin.ext; rfl,
       by intro i; apply Subtype.ext; apply Fin.ext; rfl⟩
    let f : Fin (2*n) → MvPolynomial (Part n) R := fun i => MvPolynomial.X (particleAt j) - MvPolynomial.X (particleAt i)
    change (∏ i : Fin j.val, f (Fin.castLE (Nat.le_of_lt j.isLt) i)) = ∏ i ∈ Finset.Iio j, f i
    calc
      _ = ∏ i : {i : Fin (2*n) // i<j}, f i.val := Fintype.prod_equiv e _ _ (fun _=>rfl)
      _ = _ := (Finset.prod_subtype (p := fun i : Fin (2*n) => i<j) (Finset.Iio j) (by intro i; simp) f).symm
  simp_rw [hI]
  have hio (j : Fin (2*n)) : Finset.Iio j = Finset.univ.filter (fun i=>i<j) := by ext i; simp
  have hoi (i : Fin (2*n)) : Finset.Ioi i = Finset.univ.filter (fun j=>i<j) := by ext j; simp
  simp_rw [hio,hoi,Finset.prod_filter]
  rw [Finset.prod_comm] <;> rfl

/-- Relabel the transposed standard Vandermonde matrix by actual
particle indices: rows are exponent labels and columns particles.
This matches exactly the det_apply sign convention used in Eq9. -/
noncomputable def physicalVanderMatrix (n : ℕ) :
    Matrix (Part n) (Part n) (MvPolynomial (Part n) R) :=
  Matrix.of fun r c => (MvPolynomial.X c : MvPolynomial (Part n) R)^(exponentLabel r)

theorem physicalVanderMatrix_det (n : ℕ) :
    (physicalVanderMatrix (R:=R) n).det=orderedVanderR n := by
  let V := Matrix.vandermonde (fun i : Fin (2*n) =>
    (MvPolynomial.X (particleAt i) : MvPolynomial (Part n) R))
  have he : physicalVanderMatrix (R:=R) n=V.transpose.submatrix (particleEquiv n) (particleEquiv n) := by
    apply Matrix.ext
    intro r c
    change (MvPolynomial.X c : MvPolynomial (Part n) R)^exponentLabel r = (MvPolynomial.X (particleAt (particleIndex c)))^exponentLabel r
    rw [particleAt_index]
  rw [he,Matrix.det_submatrix_equiv_self,Matrix.det_transpose]
  exact (orderedVander_det n).symm

noncomputable def copySign {n q : ℕ} (π : Fin q → Equiv.Perm (Part n)) : R :=
  ∏ f,((sign (π f) : ℤ) : R)

/-- Literal one-copy Δ expansion over all actual label perms. -/
theorem orderedVander_expansion (n : ℕ) :
    orderedVanderR (R:=R) n=
      ∑ σ : Equiv.Perm (Part n),productTerm (fun i => exponentLabel (σ i))
        ((sign σ : ℤ) : R) := by
  rw [← physicalVanderMatrix_det,Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  unfold productTerm physicalVanderMatrix
  simp [Units.smul_def,zsmul_eq_mul,Int.cast_ofNat]

theorem productTerm_mul {V : Type*} [Fintype V] [DecidableEq V]
    (d e : V → ℕ) (w v : R) :
    productTerm d w*productTerm e v=productTerm (fun i=>d i+e i) (w*v) := by
  unfold productTerm
  simp only [map_mul,pow_add,Finset.prod_mul_distrib]
  ring

theorem productTerm_prod {V I : Type*} [Fintype V] [DecidableEq V]
    (S : Finset I) (d : I → V → ℕ) (w : I → R) :
    (∏ f∈S,productTerm (d f) (w f))=
      productTerm (fun i=>∑ f∈S,d f i) (∏ f∈S,w f) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [productTerm]
  | @insert f S hf ih =>
    rw [Finset.prod_insert hf,ih,productTerm_mul,Finset.prod_insert hf]
    simp_rw [Finset.sum_insert hf]

/-- Literal q-copy ACTUAL Vandermonde product, expanded into
the same π, inputExponent and sign used by projected polynomial. -/
theorem orderedVander_power_expansion (n q : ℕ) :
    orderedVanderR (R:=R) n^q=
      ∑ π : Fin q → Equiv.Perm (Part n),productTerm (inputExponent π) (copySign π) := by
  classical
  rw [orderedVander_expansion]
  have he : (∑ σ : Equiv.Perm (Part n),productTerm (fun i=>exponentLabel (σ i)) ((sign σ : ℤ) : R))^q =
      ∏ _f : Fin q,∑ σ : Equiv.Perm (Part n),productTerm (fun i=>exponentLabel (σ i)) ((sign σ : ℤ) : R) := by
    simp
  rw [he,Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro π _
  rw [productTerm_prod]
  rfl

end FQHEResearch.JainVandermondeExpansion

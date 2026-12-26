import FQHEResearch.JainA02OffsetScaling
import FQHEResearch.JainA02Eq14Symmetry
import Mathlib.LinearAlgebra.Vandermonde

open MvPolynomial Matrix Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02RelativeSpecialization
open FQHEResearch.JainA02Eq14Factors
open FQHEResearch.JainDifferencePrime
open FQHEResearch.JainA02DegreeBudget

noncomputable def Delta (N : ℕ) : P N :=
  ∏ e : Edge N,difference e.val.1 e.val.2

theorem Delta_ne (N : ℕ) : Delta N≠0 := by
  classical
  letI : NoZeroDivisors (P N) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  unfold Delta
  apply Finset.prod_ne_zero_iff.mpr
  intro e _
  apply (difference_prime e.val.1 e.val.2 _).ne_zero
  intro h
  have he:=e.prop
  rw [h] at he
  omega

/-- Exact pair relative-order hypothesis gives actual pair
difference power. Every independent unordered difference
can be combined into complete Δ power. -/
theorem Delta_dvd_from_relative_pairs (N c : ℕ) (f : P N)
    (hp : ∀ a b : Fin (N+1),a≠b→f∈relativeIdeal a {a,b} c) :
    Delta N^c∣f := by
  classical
  letI : NoZeroDivisors (P N) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  letI : IsDomain (P N) := (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨inferInstance,inferInstance⟩
  have hne (e : Edge N) : e.val.1≠e.val.2 := by intro h; have he:=e.prop; rw [h] at he; omega
  unfold Delta
  rw [← Finset.prod_pow]
  apply variable_prime_powers Finset.univ _ _
  · intro e _
    exact difference_prime _ _ (hne e)
  · intro e _ f _ h
    apply distinct_difference_not_dvd _ _ _ _ (hne e) (hne f)
    · rintro ⟨h1,h2⟩; exact h (Subtype.ext (Prod.ext h1 h2))
    · rintro ⟨h1,h2⟩
      have he:=e.prop
      have hf:=f.prop
      rw [h1,h2] at he
      omega
  · intro e _
    apply specialization_order_dvd {e.val.1,e.val.2} e.val.1 (RingHom.id _)
      (difference e.val.1 e.val.2) _ f (hp _ _ (hne e))
    intro i hi
    simp at hi
    rcases hi with hi|hi
    · subst i; simp [diff]
    · subst i; exact dvd_refl _

/-- Finite Vandermonde determinant is the identical ordered
variable-difference product on the actual particle labels. -/
theorem Delta_det (N : ℕ) :
    Delta N=(Matrix.vandermonde (fun i : Fin (N+1)=> (MvPolynomial.X i : P N))).det := by
  classical
  rw [Matrix.det_vandermonde]
  unfold Delta
  let e : Edge N≃Σ i : Fin (N+1),{j : Fin (N+1)//i<j} :=
    ⟨fun a=>⟨a.val.1,⟨a.val.2,a.prop⟩⟩,
      fun a=>⟨(a.1,a.2.val),a.2.prop⟩,
      by intro a; cases a; rfl,
      by intro a; cases a; rfl⟩
  rw [← e.symm.prod_comp,Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  exact (Finset.prod_subtype (p:=fun j : Fin (N+1)=>i<j) (Finset.Ioi i)
    (by intro j; simp) (fun j=>MvPolynomial.X j-MvPolynomial.X i)).symm

/-- Actual Vandermonde under any particle permutation carries
its true determinant sign, including all statistics sectors. -/
theorem Delta_rename (N : ℕ) (σ : Equiv.Perm (Fin (N+1))) :
    MvPolynomial.rename σ (Delta N)=
      ((sign σ:ℤ):P N)*Delta N := by
  let V := (Matrix.vandermonde (fun i : Fin (N+1)=>(MvPolynomial.X i:P N))).transpose
  have hD : Delta N=V.det := by unfold V; rw [Matrix.det_transpose,Delta_det]
  rw [hD]
  change (MvPolynomial.rename σ).toRingHom V.det = _
  rw [RingHom.map_det]
  have he : (MvPolynomial.rename σ).toRingHom.mapMatrix V=V.submatrix id σ := by
    apply Matrix.ext
    intro i j
    change MvPolynomial.rename σ ((MvPolynomial.X j : P N)^i.val)=(MvPolynomial.X (σ j):P N)^i.val
    rw [map_pow,MvPolynomial.rename_X]
  rw [he,Matrix.det_permute']

/-- Divide away actual Δ^(p−1). The resulting polynomial
is symmetric, since exactly the physical statistics sign is
accounted for by the divisor. No pairwise extrapolation. -/
theorem quotient_symmetric (N p : ℕ) (F Q : P N)
    (h : F=Delta N^(p-1)*Q)
    (hs : ∀ σ : Equiv.Perm (Fin (N+1)),MvPolynomial.rename σ F=
      (((sign σ:ℤ):P N)^(p-1))*F) :
    ∀ σ : Equiv.Perm (Fin (N+1)),MvPolynomial.rename σ Q=Q := by
  classical
  letI : NoZeroDivisors (P N) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  intro σ
  have he := hs σ
  rw [h,map_mul,map_pow,Delta_rename,mul_pow,← mul_assoc,mul_assoc] at he
  have hsne : (((sign σ:ℤ):P N))≠0 := by
    intro hz
    have h := congrArg (MvPolynomial.constantCoeff : P N→+*ℂ) hz
    simp at h
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hsne) (pow_ne_zero _ (Delta_ne N))) (by simpa [mul_assoc] using he)

end FQHEResearch.JainA02PhysicalDelta

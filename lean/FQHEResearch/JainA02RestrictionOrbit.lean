import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic

open MvPolynomial
namespace FQHEResearch.JainA02RestrictionOrbit
variable {I J : Type*} [Fintype I] [DecidableEq J]

/-- Exact disjoint fiber decomposition of a finite particle
assignment map. This is a bijection of actual labels, not
an assumed orbit property. -/
def fiberEquiv (ρ : I→J) : (Σ j : J,{i : I//ρ i=j})≃I where
  toFun x:=x.2.val
  invFun i:=⟨ρ i,⟨i,rfl⟩⟩
  left_inv x:=by rcases x with ⟨j,⟨i,hi⟩⟩; subst j; rfl
  right_inv _:=rfl

/-- Any two assignments with equal fiber sizes differ by an
actual particle permutation, including empty fibers. -/
noncomputable def fiberPermutation (ρ τ : I→J)
    (h : ∀ j,Fintype.card {i : I//ρ i=j}=Fintype.card {i : I//τ i=j}) : Equiv.Perm I :=
  (fiberEquiv ρ).symm.trans
    ((Equiv.sigmaCongrRight (fun j=>Fintype.equivOfCardEq (h j))).trans (fiberEquiv τ))

theorem fiberPermutation_commutes (ρ τ : I→J)
    (h : ∀ j,Fintype.card {i : I//ρ i=j}=Fintype.card {i : I//τ i=j}) :
    τ ∘ fiberPermutation ρ τ h=ρ := by
  funext i
  change τ ((Fintype.equivOfCardEq (h (ρ i))) ⟨i,rfl⟩).val=ρ i
  exact ((Fintype.equivOfCardEq (h (ρ i))) ⟨i,rfl⟩).prop

/-- For a genuine symmetric polynomial, assignments with
identical fiber cardinalities yield exactly identical restricted
polynomials. This will identify all pair restrictions and all
unique maximal center partitions with canonical representatives. -/
theorem symmetric_restriction_eq {K : Type*} [CommRing K] (P : MvPolynomial I K)
    (hP : ∀ σ : Equiv.Perm I,MvPolynomial.rename σ P=P)
    (ρ τ : I→J)
    (h : ∀ j,Fintype.card {i : I//ρ i=j}=Fintype.card {i : I//τ i=j}) :
    MvPolynomial.rename ρ P=MvPolynomial.rename τ P := by
  rw [← fiberPermutation_commutes ρ τ h,← MvPolynomial.rename_rename,hP]

/-- If target labels themselves are relabeled, the restricted
polynomial is exactly the same up to an actual variable
permutation; in particular nonzero status is invariant. -/
theorem target_relabel_nonzero {K J' : Type*} [CommRing K]
    (P : MvPolynomial I K) (ρ : I→J) (e : J≃J') :
    MvPolynomial.rename (e ∘ ρ) P≠0↔MvPolynomial.rename ρ P≠0 := by
  rw [← MvPolynomial.rename_rename]
  constructor
  · intro h hz
    rw [hz,map_zero] at h
    exact h rfl
  · intro h hz
    apply h
    apply (MvPolynomial.renameEquiv K e).injective
    simpa [MvPolynomial.renameEquiv_apply] using hz

end FQHEResearch.JainA02RestrictionOrbit

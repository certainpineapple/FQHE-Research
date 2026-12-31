import FQHEResearch.JainJK02MatchingEdge
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped BigOperators
namespace FQHEResearch.JainJK02EndpointProduct

variable {ι E R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- All singleton shifts on the same vertex collect into one
linear factor. This is the exact algebraic log derivative, not
an analytic assertion. -/
theorem vertex_product (ε : R) (hε : ε*ε=0) (s : Finset E) (a : E→R) :
    (∏ e∈s, (1+a e*ε)) = 1+(∑ e∈s,a e)*ε := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert e s he ih=>
    rw [Finset.prod_insert he,Finset.sum_insert he,ih]
    exact JainJK02MatchingEdge.combine_endpoint (a e) (∑ j∈s,a j) ε hε

/-- A contribution supported at the two distinct endpoints of an
edge can be represented uniformly as a product over all labels. -/
theorem two_endpoint_product (i j : ι) (hij : i≠j) (ε : ι→R) (a b : R) :
    (∏ l : ι, (1+(if l=i then a else if l=j then b else 0)*ε l))=
      (1+a*ε i)*(1+b*ε j) := by
  classical
  let F : ι→R := fun l=>1+(if l=i then a else if l=j then b else 0)*ε l
  change (∏ l,F l)=_
  rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ i)]
  have hj : j∈(Finset.univ : Finset ι).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ F hj]
  have hrest : (∏ l∈((Finset.univ : Finset ι).erase i).erase j,F l)=1 := by
    apply Finset.prod_eq_one
    intro l hl
    have hlj := (Finset.mem_erase.mp hl).1
    have hli := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    simp [F,hlj,hli]
  rw [hrest,mul_one]
  simp [F,hij.symm]

/-- Retain all edge incidences and group singleton factors by their
actual physical labels. Empty vertices give 1. -/
theorem regroup_endpoint (ε : ι→R) (hε : ∀ i,ε i*ε i=0)
    (s : Finset E) (A : E→ι→R) :
    (∏ e∈s, ∏ l:ι, (1+A e l*ε l)) =
      ∏ l:ι, (1+(∑ e∈s,A e l)*ε l) := by
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro l _
  exact vertex_product (ε l) (hε l) s (fun e=>A e l)

end FQHEResearch.JainJK02EndpointProduct

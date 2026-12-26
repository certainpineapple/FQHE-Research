import FQHEResearch.JainA02DegreeBudget
import Mathlib.Algebra.MvPolynomial.Rename

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02CollapseDegree
variable {I J K : Type*} [Fintype I] [DecidableEq I] [DecidableEq J] [Field K]

/-- Exact exponent under a many-to-one physical particle
identification: all exponents in a fiber are added. -/
theorem mapDomain_fiber (ρ : I→J) (d : I→₀ℕ) (j : J) :
    Finsupp.mapDomain ρ d j=∑ i∈Finset.univ.filter (fun i=>ρ i=j),d i := by
  classical
  unfold Finsupp.mapDomain
  rw [Finsupp.sum_apply,Finsupp.sum]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_filter]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  have hz : d i=0 := Finsupp.not_mem_support_iff.mp hi
  simp [hz]

/-- Every actual nonzero coefficient after collapsing variables
comes from at least one original support monomial. This rules
out artificial degree increase from cancellations. -/
theorem rename_coeff_witness (ρ : I→J) (P : MvPolynomial I K) (e : J→₀ℕ)
    (he : MvPolynomial.coeff e (MvPolynomial.rename ρ P)≠0) :
    ∃ d∈P.support,Finsupp.mapDomain ρ d=e := by
  classical
  by_contra h
  push_neg at h
  apply he
  have hp : P=∑ d∈P.support,MvPolynomial.monomial d (MvPolynomial.coeff d P) := MvPolynomial.as_sum P
  rw [hp,map_sum]
  simp only [MvPolynomial.rename_monomial,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  apply Finset.sum_eq_zero
  intro d hd
  have hn := h d hd
  simp [hn,Ne.symm hn]

/-- True degree under particle identification: a collapsed
variable has per-variable bound equal to the sum of the
original per-variable bounds over its actual fiber. -/
theorem collapse_degree_bound (ρ : I→J) (P : MvPolynomial I K) (B : I→ℕ)
    (hB : ∀ i,MvPolynomial.degreeOf i P≤B i) (j : J) :
    MvPolynomial.degreeOf j (MvPolynomial.rename ρ P)≤
      ∑ i∈Finset.univ.filter (fun i=>ρ i=j),B i := by
  classical
  rw [MvPolynomial.degreeOf_le_iff]
  intro e he
  obtain ⟨d,hd,hde⟩ := rename_coeff_witness ρ P e (MvPolynomial.mem_support_iff.mp he)
  rw [← hde,mapDomain_fiber]
  apply Finset.sum_le_sum
  intro i _
  exact le_trans (MvPolynomial.monomial_le_degreeOf i hd) (hB i)

/-- Literal unshifted residual P degree bound after Δ^(p−1)
is 3n−3. This is the per-particle arithmetic of original
common physical flux M_p=p(2n−1)+n−2. -/
theorem residual_degree_arithmetic (n p d : ℕ) (hn : 1≤n) (hp : 1≤p)
    (h : (p-1)*(2*n-1)+d≤p*(2*n-1)+n-2) :
    d≤3*n-3 := by
  have he : p-1+1=p := by omega
  have hm := congrArg (fun x : ℕ=>x*(2*n-1)) he
  change (p-1+1)*(2*n-1)=p*(2*n-1) at hm
  rw [Nat.add_mul,Nat.one_mul] at hm
  omega

/-- Pair-center fiber contains exactly two particles;
singleton fiber exactly one. These are the exact original
physical degree bounds before factoring Eq14. -/
theorem center_fiber_bound (ρ : I→J) (P : MvPolynomial I K) (n : ℕ)
    (h : ∀ i,MvPolynomial.degreeOf i P≤3*n-3) (j : J)
    (hc : (Finset.univ.filter (fun i:I=>ρ i=j)).card=2) :
    MvPolynomial.degreeOf j (MvPolynomial.rename ρ P)≤6*n-6 := by
  have he := collapse_degree_bound ρ P (fun _=>3*n-3) h j
  rw [Finset.sum_const,hc,nsmul_eq_mul] at he
  omega

theorem singleton_fiber_bound (ρ : I→J) (P : MvPolynomial I K) (n : ℕ)
    (h : ∀ i,MvPolynomial.degreeOf i P≤3*n-3) (j : J)
    (hc : (Finset.univ.filter (fun i:I=>ρ i=j)).card=1) :
    MvPolynomial.degreeOf j (MvPolynomial.rename ρ P)≤3*n-3 := by
  have he := collapse_degree_bound ρ P (fun _=>3*n-3) h j
  rw [Finset.sum_const,hc,nsmul_eq_mul] at he
  omega

end FQHEResearch.JainA02CollapseDegree

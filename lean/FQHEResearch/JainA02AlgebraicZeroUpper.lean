import FQHEResearch.JainA02DeltaRelativeMinimum
import FQHEResearch.JainA02ResidualDimension
import FQHEResearch.JainA02IncidentDegree

open MvPolynomial
open Matrix Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainA02AlgebraicZeroUpper
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA02DeltaRelativeMinimum
open FQHEResearch.JainA02FirstPairPhysical
open FQHEResearch.JainA02ResidualDimension
open FQHEResearch.JainA02LinearDivision
open FQHEResearch.JainA02DegreeBudget
open FQHEResearch.JainA02Eq14Factors
open FQHEResearch.JainA02IncidentDegree
open FQHEResearch.JainDifferencePrime
open FQHEResearch.JainA02CollapseDegree

/-- Exact LLL algebraic zero-mode conditions of original Eq12:
physical statistics, flux degree cap and 2/3/4/5-body relative
diagonal ideals. The physical orthogonal angular projector
equivalence must supply these, separately. -/
structure AlgebraicZero {N : ℕ} (n p : ℕ) (F : P N) : Prop where
  physicalCount : N+1=2*n
  parity : ∀ σ : Equiv.Perm (Fin (N+1)),MvPolynomial.rename σ F=
      (((sign σ:ℤ):P N)^(p-1))*F
  fluxDegree : ∀ i,MvPolynomial.degreeOf i F≤p*(2*n-1)+n-2
  cluster2 : ∀ (S : Finset (Fin (N+1))) (o : Fin (N+1)), S.card = 2 → o ∈ S → F ∈ relativeIdeal o S (p-1)
  cluster3 : ∀ (S : Finset (Fin (N+1))) (o : Fin (N+1)), S.card = 3 → o ∈ S → F ∈ relativeIdeal o S (3*p-1)
  cluster4 : ∀ (S : Finset (Fin (N+1))) (o : Fin (N+1)), S.card = 4 → o ∈ S → F ∈ relativeIdeal o S (6*p)
  cluster5 : ∀ (S : Finset (Fin (N+1))) (o : Fin (N+1)), S.card = 5 → o ∈ S → F ∈ relativeIdeal o S (10*p+1)

/-- Δ's exact degree per actual particle is the number N
of other particles. -/
theorem Delta_coordinate_degree (N : ℕ) (i : Fin (N+1)) :
    MvPolynomial.degreeOf i (Delta N)=N := by
  classical
  letI : NoZeroDivisors (P N) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  have hn (e : Edge N) : e.val.1≠e.val.2 := by intro h; have he:=e.prop; rw [h] at he; omega
  have hne (e : Edge N) : difference (R:=ℂ) e.val.1 e.val.2≠0 :=
    (difference_prime _ _ (hn e)).ne_zero
  unfold Delta
  have he (S : Finset (Edge N)) :
      MvPolynomial.degreeOf i (∏ e∈S,difference (R:=ℂ) e.val.1 e.val.2)=
        ∑ e∈S,if i=e.val.1∨i=e.val.2 then 1 else 0 := by
    induction S using Finset.induction_on with
    | empty=>
      rw [Finset.prod_empty,Finset.sum_empty,show (1 : P N)=C (1:ℂ) from (map_one (C : ℂ→+*P N)).symm,MvPolynomial.degreeOf_C]
    | @insert e S he ih =>
      rw [Finset.prod_insert he,Finset.sum_insert he,degree_mul_exact i _ _ (hne e)
        (Finset.prod_ne_zero_iff.mpr (fun e _=>hne e)),difference_degree i _ _ (hn e),ih]
  rw [he Finset.univ,← Finset.sum_filter]
  rw [Finset.sum_subtype (p:=fun e : Edge N=>i=e.val.1∨i=e.val.2)
    (Finset.univ.filter _) (by intro e; simp) (fun _=>1)]
  rw [← (incidentEquiv i).symm.sum_comp]
  simp

/-- The exact residual of any nonzero physical algebraic
H0 candidate has the FirstResidual contract. Δ parity,
actual flux cap, and all three lower relative-order powers
are rigorously removed, with no A03/rank premise. -/
theorem algebraic_zero_residual {N n p : ℕ} (hn : 1≤n) (hp : 1≤p)
    (F : P N) (hF : AlgebraicZero n p F) (hne : F≠0) :
    ∃ Q : P N,Q≠0∧F=Delta N^(p-1)*Q∧FirstResidual n Q := by
  classical
  obtain ⟨Q,hQ⟩ := Delta_dvd_from_relative_pairs N (p-1) F
    (fun a b hab=>hF.cluster2 {a,b} a (by simp [hab]) (by simp))
  have hQne : Q≠0 := by intro h; apply hne; rw [hQ,h,mul_zero]
  refine ⟨Q,hQne,hQ,?_⟩
  refine ⟨hF.physicalCount,quotient_symmetric N p F Q hQ hF.parity,?_,?_,?_,?_⟩
  · intro i
    have he:=hF.fluxDegree i
    rw [hQ,degree_mul_exact i _ _ (pow_ne_zero _ (Delta_ne N)) hQne,
      degree_pow_exact i _ (Delta_ne N),Delta_coordinate_degree] at he
    have hN : N=2*n-1 := by have h:=hF.physicalCount; omega
    rw [show (p-1)*N=(p-1)*(2*n-1) by rw [hN]] at he
    exact residual_degree_arithmetic n p _ hn hp he
  · intro S o hS ho
    have he := quotient_relative_order S o ho F Q hQ (hF.cluster3 S o hS ho)
    rw [hS] at he
    have hh : 3*p-1-(p-1)*Nat.choose 3 2=2 := by norm_num; omega
    rwa [hh] at he
  · intro S o hS ho
    have he := quotient_relative_order S o ho F Q hQ (hF.cluster4 S o hS ho)
    rw [hS] at he
    have hh : 6*p-(p-1)*Nat.choose 4 2=6 := by rw [show Nat.choose 4 2=6 by decide]; omega
    rwa [hh] at he
  · intro S o hS ho
    have he := quotient_relative_order S o ho F Q hQ (hF.cluster5 S o hS ho)
    rw [hS] at he
    have hh : 10*p+1-(p-1)*Nat.choose 5 2=11 := by rw [show Nat.choose 5 2=10 by decide]; omega
    rwa [hh] at he

/-- True linear algebraic zero-mode space, prior to the
physical projector identification. -/
noncomputable def algebraicZeroSpace (N n p : ℕ) (hN : N+1=2*n) : Submodule ℂ (P N) where
  carrier := {F | AlgebraicZero n p F}
  zero_mem' := by
    refine ⟨hN,?_,?_,?_,?_,?_,?_⟩
    · intro σ; simp
    · intro i; simp
    · intro S o hS ho; exact Ideal.zero_mem _
    · intro S o hS ho; exact Ideal.zero_mem _
    · intro S o hS ho; exact Ideal.zero_mem _
    · intro S o hS ho; exact Ideal.zero_mem _
  add_mem' := by
    intro F G hF hG
    refine ⟨hN,?_,?_,?_,?_,?_,?_⟩
    · intro σ; rw [map_add,hF.parity,hG.parity,mul_add]
    · intro i; exact le_trans (MvPolynomial.degreeOf_add_le _ _ _) (max_le (hF.fluxDegree i) (hG.fluxDegree i))
    · intro S o hS ho; exact Ideal.add_mem _ (hF.cluster2 S o hS ho) (hG.cluster2 S o hS ho)
    · intro S o hS ho; exact Ideal.add_mem _ (hF.cluster3 S o hS ho) (hG.cluster3 S o hS ho)
    · intro S o hS ho; exact Ideal.add_mem _ (hF.cluster4 S o hS ho) (hG.cluster4 S o hS ho)
    · intro S o hS ho; exact Ideal.add_mem _ (hF.cluster5 S o hS ho) (hG.cluster5 S o hS ho)
  smul_mem' := by
    intro r F hF
    change AlgebraicZero n p (r • F)
    rw [Algebra.smul_def]
    change AlgebraicZero n p (MvPolynomial.C r*F)
    refine ⟨hN,?_,?_,?_,?_,?_,?_⟩
    · intro σ; rw [map_mul,MvPolynomial.rename_C,hF.parity]; ring
    · intro i
      have he:=MvPolynomial.degreeOf_mul_le i (MvPolynomial.C r) F
      rw [MvPolynomial.degreeOf_C,zero_add] at he
      exact le_trans he (hF.fluxDegree i)
    · intro S o hS ho; exact Ideal.mul_mem_left _ _ (hF.cluster2 S o hS ho)
    · intro S o hS ho; exact Ideal.mul_mem_left _ _ (hF.cluster3 S o hS ho)
    · intro S o hS ho; exact Ideal.mul_mem_left _ _ (hF.cluster4 S o hS ho)
    · intro S o hS ho; exact Ideal.mul_mem_left _ _ (hF.cluster5 S o hS ho)

/-- Actual original Eq12 polynomial constraints imply the
A02 dimension upper bound, by a genuine linear division map
and previously derived non-circular residual detector. -/
theorem algebraic_zero_finrank_upper (N n p : ℕ) (hN : N+1=2*n) (hn : 1≤n) (hp : 1≤p) :
    Module.finrank ℂ (algebraicZeroSpace N n p hN)≤(n+1)/2 := by
  classical
  letI : NoZeroDivisors (P N) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  let Z:=algebraicZeroSpace N n p hN
  let W:=firstResidualSpace N n hN
  obtain ⟨D,hD⟩ := exists_linear_division (Delta N^(p-1)) (pow_ne_zero _ (Delta_ne N))
  have hW (f : Z) : D f.val∈W := by
    by_cases h : f.val=0
    · rw [h,map_zero]; exact Submodule.zero_mem _
    · obtain ⟨Q,hQne,hQ,hC⟩ := algebraic_zero_residual hn hp f.val f.prop h
      rw [hQ,hD]
      exact hC
  let L : Z→ₗ[ℂ]W := (D.comp Z.subtype).codRestrict W hW
  have hL : Function.Injective L := by
    intro f g he
    have hh := congrArg Subtype.val he
    change D f.val=D g.val at hh
    have undo (q : Z) : Delta N^(p-1)*D q.val=q.val := by
      by_cases h : q.val=0
      · rw [h,map_zero,mul_zero]
      · obtain ⟨Q,hQne,hQ,hC⟩ := algebraic_zero_residual hn hp q.val q.prop h
        rw [hQ,hD]
    apply Subtype.ext
    rw [← undo f,← undo g,hh]
  obtain ⟨T,hT⟩ := original_residual_injection N n hN hn
  let J:=T.comp L
  have hJ : Function.Injective J := hT.comp hL
  letI : FiniteDimensional ℂ Z := FiniteDimensional.of_injective J hJ
  have he := LinearMap.finrank_le_finrank_of_injective hJ
  simpa [Module.finrank_pi_fintype] using he

end FQHEResearch.JainA02AlgebraicZeroUpper

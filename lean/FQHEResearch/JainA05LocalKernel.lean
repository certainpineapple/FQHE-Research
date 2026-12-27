import FQHEResearch.JainA02PhysicalH0
import FQHEResearch.JainA08Occupation

/-! Paper I, §§9–10. The unrestricted local clustering space and
its symmetric residual. This definition applies to odd particle counts
and does not use a highest-weight or a magnetic flux hypothesis. -/

open MvPolynomial
namespace FQHEResearch.JainA05LocalKernel
open FQHEResearch.JainA08Occupation
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA02DeltaRelativeMinimum
open FQHEResearch.JainA02AlgebraicZeroUpper
open FQHEResearch.JainA02DegreeBudget

variable {q p : ℕ}

noncomputable def K (q p : ℕ) : Submodule ℂ (P q) where
  carrier := {f | Statistics p f ∧ ∀ S ∈ activeClusters q, ∀ o ∈ S,
    f ∈ relativeIdeal o S (cutoff p S.card)}
  zero_mem' := ⟨fun _ => by simp,fun _ _ _ _ => Ideal.zero_mem _⟩
  add_mem' := fun hf hg => ⟨fun σ => by rw [map_add,hf.1 σ,hg.1 σ,mul_add],
    fun S h o ho => Ideal.add_mem _ (hf.2 S h o ho) (hg.2 S h o ho)⟩
  smul_mem' := by
    intro a f hf
    refine ⟨fun σ => ?_,fun S h o ho => ?_⟩
    · rw [map_smul,hf.1 σ,mul_smul_comm]
    · rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (hf.2 S h o ho)

theorem K_iff (f : P q) : f ∈ K q p ↔ Statistics p f ∧
    ∀ S ∈ activeClusters q, ∀ o ∈ S, f ∈ relativeIdeal o S (cutoff p S.card) := Iff.rfl

theorem K_physical {M : ℕ} (p : ℕ) (g : ℕ → ℝ) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j)
    (f : FluxSpace q M) :
    f.val ∈ K q p ↔ Statistics p f.val ∧ H0 p g (physicalEquiv _ _ f) = 0 := by
  rw [K_iff,H0_relative_iff p g hg f]

structure Residual (f : P q) : Prop where
  sym : ∀ σ : Equiv.Perm (Fin (q+1)), rename σ f = f
  cluster3 : ∀ (S : Finset (Fin (q+1))) (o : Fin (q+1)),
    S.card = 3 → o ∈ S → f ∈ relativeIdeal o S 2
  cluster4 : ∀ (S : Finset (Fin (q+1))) (o : Fin (q+1)),
    S.card = 4 → o ∈ S → f ∈ relativeIdeal o S 6
  cluster5 : ∀ (S : Finset (Fin (q+1))) (o : Fin (q+1)),
    S.card = 5 → o ∈ S → f ∈ relativeIdeal o S 11

theorem residual_of_division {f Q : P q} (hp : 1 ≤ p) (hf : f ∈ K q p)
    (hQ : f = Delta q^(p-1)*Q) : Residual Q := by
  refine ⟨quotient_symmetric q p f Q hQ hf.1,?_,?_,?_⟩
  all_goals
    intro S o hS ho
    have hmem : S ∈ activeClusters q := by simp [activeClusters,hS]
    have hc := quotient_relative_order S o ho f Q hQ (hf.2 S hmem o ho)
    rw [hS] at hc
    norm_num [cutoff,Nat.choose] at hc
    convert hc using 2
    omega

theorem K_division {f : P q} (hp : 1 ≤ p) (hf : f ∈ K q p) :
    ∃ Q : P q, f = Delta q^(p-1)*Q ∧ Residual Q := by
  obtain ⟨Q,hQ⟩ := Delta_dvd_from_relative_pairs q (p-1) f (by
    intro a b hab
    have h : ({a,b} : Finset _).card = 2 := by simp [hab]
    have hmem : ({a,b} : Finset _) ∈ activeClusters q := by simp [activeClusters,h]
    simpa [cutoff,h] using hf.2 {a,b} hmem a (by simp))
  exact ⟨Q,hQ,residual_of_division hp hf hQ⟩

theorem quotient_degree {f Q : P q} (hQ : f = Delta q^(p-1)*Q)
    (hn : Q ≠ 0) (i : Fin (q+1)) :
    degreeOf i f = (p-1)*q + degreeOf i Q := by
  rw [hQ,degree_mul_exact i _ _ (pow_ne_zero _ (Delta_ne q)) hn,
    degree_pow_exact i _ (Delta_ne q),Delta_coordinate_degree]

end FQHEResearch.JainA05LocalKernel

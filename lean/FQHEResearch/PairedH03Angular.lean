import FQHEResearch.PairedH03Top
import FQHEResearch.PairedH03Kernel
import FQHEResearch.JainA06Grade

/-! Physical total degree and fermionic statistics, with no bound
on individual orbital indices. -/

noncomputable section
namespace FQHEResearch.PairedH03
open MvPolynomial JainA02RelativeIdeal JainA02PhysicalDelta JainA06

variable {N R p j : ℕ} {ψ : P N} {t : ℂ}

def angular (m p j : ℕ) := m.choose 2 * (p-1) + blockDegree m j

theorem angular_four (hm : Large (N+1) R) (hp : 2 ≤ p) (j : ℕ) :
    4*(angular (N+1) p j : ℤ) =
      4*((p:ℤ)-1)*((N+1).choose 2 : ℤ) + 3*((N+1:ℕ):ℤ)*(((N+1:ℕ):ℤ)-2) -
        ((N+1:ℕ):ℤ)%2 + 4*j := by
  unfold angular
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one,block_int hm j]
  have h := degree_four (N+1)
  linear_combination h

theorem physical_iff :
    ψ ∈ electron N p (blockDegree (N+1) j) t ↔
      IsHomogeneous ψ (angular (N+1) p j) ∧
      ∃ Q : P N, ψ = Delta N^(p-1)*Q ∧ JainA05LocalKernel.Residual Q ∧ sixth Q ∧ Contact t Q := by
  rw [electron_mem]
  constructor
  · rintro ⟨Q,hQ,rfl⟩
    exact ⟨(Delta_grade _ _).mul hQ.1,Q,rfl,hQ.2⟩
  rintro ⟨hg,Q,hψ,hQ⟩
  subst ψ
  refine ⟨Q,⟨?_,hQ⟩,rfl⟩
  by_cases h : Q = 0
  · rw [h]
    exact (homogeneousSubmodule _ _ _).zero_mem
  letI : NoZeroDivisors (P N) := finiteMvPolynomial_noZeroDivisors ℂ _
  obtain ⟨n,he,hn⟩ := homogeneous_division hg
    (mul_ne_zero (pow_ne_zero _ (Delta_ne N)) h) (Delta_grade _ _)
  rw [show blockDegree (N+1) j = n from Nat.add_left_cancel he]
  exact hn

theorem fermionic {D : ℕ} (hp : 2 ≤ p) (he : Even p) (hψ : ψ ∈ electron N p D t)
    (σ : Equiv.Perm (Fin (N+1))) :
    rename σ ψ = ((Equiv.Perm.sign σ : ℤ) : P N)*ψ := by
  obtain ⟨Q,hQ,rfl⟩ := electron_mem.mp hψ
  rw [map_mul,map_pow,Delta_rename,hQ.2.1.sym,mul_pow,mul_assoc]
  have ho : Odd (p-1) := by obtain ⟨k,hk⟩ := he; exact ⟨k-1,by omega⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs,ho.neg_one_pow]

end FQHEResearch.PairedH03

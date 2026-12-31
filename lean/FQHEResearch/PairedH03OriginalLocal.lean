import FQHEResearch.PairedH03Independent
import FQHEResearch.PairedH03Upper
import FQHEResearch.PairedH03Pure
import FQHEResearch.PairedH03Angular
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! H03: exact homogeneous local-jet disk counts, with the original
size, angular degree, statistics and coexistence parameter. This is
a statement about the explicitly defined polynomial kernel, not a
separate analytic realization of a disk Hamiltonian. -/
noncomputable section
namespace FQHEResearch.PairedH03
open Module MvPolynomial JainA02RelativeIdeal JainA02PhysicalDelta JainA05LocalKernel

variable {N p j R : ℕ} {t : ℂ}

theorem disk_exact (hm : Large (N+1) R) (hj : j ≤ R) (ht : t ≠ 0) :
    finrank ℂ (disk N (blockDegree (N+1) j) t) =
      count false (N+1) j + if t = critical then count true (N+1) j else 0 := by
  letI := finite_disk N (blockDegree (N+1) j) t
  have hr := regular_le_disk hm hj t
  apply le_antisymm (disk_upper hm hj ht)
  by_cases hc : t = critical
  · subst t
    rw [if_pos rfl]
    letI : Module.Finite ℂ (regularSpace N j critical) :=
      Module.Finite.of_injective (Submodule.inclusion hr) (Submodule.inclusion_injective hr)
    letI : Module.Finite ℂ (pairedSpace N j) :=
      Module.Finite.of_injective (Submodule.inclusion paired_le_disk)
        (Submodule.inclusion_injective paired_le_disk)
    have hs := Submodule.finrank_sup_add_finrank_inf_eq
      (regularSpace N j critical) (pairedSpace N j)
    rw [(regular_disjoint hm hj ht).eq_bot,finrank_bot,add_zero,
      regular_dim hm hj ht,(paired_exact hm hj).2] at hs
    calc
      _ = finrank ℂ (regularSpace N j critical ⊔ pairedSpace N j :
          Submodule ℂ (P N)) := hs.symm
      _ ≤ _ := Submodule.finrank_mono (sup_le hr paired_le_disk)
  · rw [if_neg hc,add_zero,← regular_dim hm hj ht]
    exact Submodule.finrank_mono hr

theorem electron_exact (p : ℕ) (hm : Large (N+1) R) (hj : j ≤ R) (ht : t ≠ 0) :
    finrank ℂ (electron N p (blockDegree (N+1) j) t) =
      count false (N+1) j + if t = critical then count true (N+1) j else 0 := by
  rw [electron_dim]
  exact disk_exact hm hj ht

theorem even_electron_exact (p : ℕ) (hm : Large (N+1) R) (hj : j ≤ R)
    (he : Even (N+1)) :
    2 * finrank ℂ (electron N p (blockDegree (N+1) j) critical) =
      3 * count false (N+1) j := by
  have hmod : (N+1)%2 = 0 := by
    obtain ⟨k,hk⟩ := he
    omega
  rw [electron_exact p hm hj (show critical ≠ 0 by norm_num [critical]),if_pos rfl]
  exact even_enhancement hmod j

theorem original_local_disk_count (hp : 2 ≤ p) (he : Even p) (ht : t ≠ 0)
    (hm : 4*R+2+5*(1+Nat.sqrt (1+4*R)) < N+1) (hj : j ≤ R) :
    finrank ℂ (electron N p (blockDegree (N+1) j) t) =
      count false (N+1) j + (if t = critical then count true (N+1) j else 0) ∧
    4*(angular (N+1) p j : ℤ) =
      4*((p:ℤ)-1)*((N+1).choose 2 : ℤ) +
        3*((N+1:ℕ):ℤ)*(((N+1:ℕ):ℤ)-2) - ((N+1:ℕ):ℤ)%2 + 4*j ∧
    (∀ ψ : P N, ψ ∈ electron N p (blockDegree (N+1) j) t ↔
      IsHomogeneous ψ (angular (N+1) p j) ∧
      ∃ Q : P N, ψ = Delta N^(p-1)*Q ∧ Residual Q ∧ sixth Q ∧ Contact t Q) ∧
    (∀ ψ ∈ electron N p (blockDegree (N+1) j) t,
      ∀ σ : Equiv.Perm (Fin (N+1)),
        rename σ ψ = ((Equiv.Perm.sign σ : ℤ) : P N)*ψ) ∧
    (Even (N+1) → t = critical →
      2 * finrank ℂ (electron N p (blockDegree (N+1) j) t) =
        3 * count false (N+1) j) := by
  have hm' : Large (N+1) R := hm
  refine ⟨electron_exact p hm' hj ht,angular_four hm' hp j,?_,?_,?_⟩
  · intro ψ
    exact physical_iff
  · intro ψ hψ σ
    exact fermionic hp he hψ σ
  · intro hEven hc
    subst t
    exact even_electron_exact p hm' hj hEven

end FQHEResearch.PairedH03

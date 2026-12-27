import FQHEResearch.JainA08Occupation
import Mathlib.LinearAlgebra.Span.Basic

/-! Paper I, §21. Orbit sums in the physical exchange character. For
fermions these are Slater alternants. For bosons the stabiliser size is
a common nonzero factor in each orbit and needs no division here. -/

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA08Orbit
open FQHEResearch.JainA08Occupation

variable {n : ℕ}

noncomputable def character (p : ℕ) (σ : Equiv.Perm (Fin n)) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ)^(p-1)

theorem character_mul (p : ℕ) (τ σ : Equiv.Perm (Fin n)) :
    character p (τ*σ) = character p τ * character p σ := by
  simp only [character,map_mul,Units.val_mul,Int.cast_mul,mul_pow]

theorem character_square (p : ℕ) (σ : Equiv.Perm (Fin n)) :
    character p σ * character p σ = 1 := by
  have he : character p σ⁻¹ = character p σ := by simp [character,Equiv.Perm.sign_inv]
  calc
    _ = character p σ⁻¹ * character p σ := by rw [he]
    _ = 1 := by rw [← character_mul, inv_mul_cancel]; simp [character]

theorem statistics_iff (p : ℕ) (f : MvPolynomial (Fin n) ℂ) :
    Statistics p f ↔ ∀ σ : Equiv.Perm (Fin n), rename σ f = character p σ • f := by
  simp only [Statistics,character,Algebra.smul_def]
  change _ ↔ ∀ σ : Equiv.Perm (Fin n), rename σ f =
    C (((Equiv.Perm.sign σ : ℤ) : ℂ)^(p-1)) * f
  simp only [map_pow,map_intCast]

noncomputable def orbit (p : ℕ) (d : Fin n →₀ ℕ) : MvPolynomial (Fin n) ℂ :=
  ∑ σ : Equiv.Perm (Fin n), character p σ • rename σ (MvPolynomial.monomial d (1:ℂ))

theorem orbit_statistics (p : ℕ) (d : Fin n →₀ ℕ) :
    Statistics p (orbit p d) := by
  refine (statistics_iff _ _).mpr (fun τ => ?_)
  unfold orbit
  rw [map_sum,Finset.smul_sum]
  symm
  rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [show Equiv.mulLeft τ σ = τ*σ from rfl]
  simp only [character_mul,smul_smul,
    ← mul_assoc,character_square,one_mul,map_smul,rename_rename]
  rfl

theorem orbit_supported (p : ℕ) (r : Fin n → ℕ) {d : Fin n →₀ ℕ}
    (hd : Allowed p r d) : Supported p r (orbit p d) := by
  classical
  intro e he
  by_contra hn
  apply he
  rw [orbit,MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro σ _
  have hne : Finsupp.mapDomain σ d ≠ e := fun h => hn (h ▸ hd.mapDomain σ)
  simp [MvPolynomial.coeff_smul,rename_monomial,coeff_monomial,hne,Ne.symm hne]

/-- Reconstruction by averaging, including the bosonic repeated powers. -/
theorem orbit_expansion (p : ℕ) {f : MvPolynomial (Fin n) ℂ} (hf : Statistics p f) :
    (∑ d ∈ f.support, MvPolynomial.coeff d f • orbit p d) =
    (Fintype.card (Equiv.Perm (Fin n)) : ℂ) • f := by
  classical
  unfold orbit
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  have hsum (σ : Equiv.Perm (Fin n)) :
      (∑ d ∈ f.support, MvPolynomial.coeff d f •
        character p σ • rename σ (MvPolynomial.monomial d (1:ℂ))) = f := by
    calc
      _ = character p σ • rename σ (∑ d ∈ f.support,
          MvPolynomial.monomial d (MvPolynomial.coeff d f)) := by
        rw [map_sum,Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro d _
        rw [smul_comm,← map_smul,MvPolynomial.smul_monomial,smul_eq_mul,mul_one]
      _ = f := by
        rw [← MvPolynomial.as_sum f,(statistics_iff _ _).mp hf,
          smul_smul,character_square,one_smul]
  simp only [hsum, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

end FQHEResearch.JainA08Orbit

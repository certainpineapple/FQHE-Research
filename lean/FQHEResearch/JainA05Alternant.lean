import FQHEResearch.JainA05RowPermutation
import FQHEResearch.JainA08Orbit

/-! Paper I, §9. The polynomial-row determinant is the exchange
symmetrization of a single ordered assignment of rows. -/

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA05Alternant
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA02OperatorDeterminant
open FQHEResearch.JainA05LocalRows
open FQHEResearch.JainA05RowSweep
open FQHEResearch.JainA05RowPermutation
open FQHEResearch.JainA08Occupation
open FQHEResearch.JainA08Orbit

variable {q p : ℕ}

noncomputable def exchange (q p : ℕ) : P q →ₗ[ℂ] P q where
  toFun f := ∑ σ : Equiv.Perm (Fin (q+1)), character p σ • rename σ f
  map_add' f g := by simp only [map_add,smul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [map_smul,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun _ _ => smul_comm _ _ _)

theorem exchange_apply (p : ℕ) (f : P q) :
    exchange q p f = ∑ σ : Equiv.Perm (Fin (q+1)), character p σ • rename σ f := rfl

theorem exchange_statistics (p : ℕ) (f : P q) : Statistics p (exchange q p f) := by
  rw [statistics_iff]
  intro τ
  rw [exchange_apply,map_sum,Finset.smul_sum]
  symm
  rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
  apply Finset.sum_congr rfl
  intro σ _
  change character p τ • character p (τ*σ) • rename (τ*σ) f = _
  rw [smul_smul,character_mul,← mul_assoc,character_square,one_mul,map_smul,rename_rename]
  rfl

theorem exchange_fixed (p : ℕ) {f : P q} (hf : Statistics p f) :
    exchange q p f = (Fintype.card (Equiv.Perm (Fin (q+1))) : ℂ) • f := by
  rw [exchange_apply]
  simp only [(statistics_iff p f).mp hf,smul_smul,character_square,one_smul,
    Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]

theorem vandermonde_perm (σ : Equiv.Perm (Fin (q+1))) (hp : 1 ≤ p) :
    rename σ (chargedVandermonde ^ p : P q) =
      (character p σ * ((Equiv.Perm.sign σ : ℤ) : ℂ)) • (chargedVandermonde ^ p : P q) := by
  rw [charged_eq_Delta,map_pow,Delta_rename,mul_pow,Algebra.smul_def]
  change _ = C (character p σ * ((Equiv.Perm.sign σ : ℤ) : ℂ)) * _
  rw [character,← pow_succ,Nat.sub_add_cancel hp,map_pow,map_intCast]

theorem localDet_exchange (hp : 1 ≤ p) (r : Fin (q+1) → Row) :
    localDet p r = exchange q p (sweepRows (chargedVandermonde ^ p) r) := by
  rw [exchange_apply,localDet,operatorDet]
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin (q+1))))]
  apply Finset.sum_congr rfl
  intro σ _
  rw [sweepRows_perm,vandermonde_perm σ hp,sweepRows_apply,sweep_smul,smul_smul,
    ← mul_assoc,character_square,one_mul]
  simp only [signedSweep,Equiv.inv_apply,Equiv.Perm.sign_inv]
  rfl

theorem U_statistics (hp : 1 ≤ p) {f : P q} (hf : f ∈ U q p) : Statistics p f := by
  rw [statistics_iff]
  intro σ
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨r,rfl⟩ := hf
    rw [localDet_exchange hp]
    exact (statistics_iff _ _).mp (exchange_statistics _ _) σ
  | zero => rw [map_zero,smul_zero]
  | add f g _ _ h k => rw [map_add,h,k,smul_add]
  | smul c f _ h => rw [map_smul,h,smul_comm]

end FQHEResearch.JainA05Alternant

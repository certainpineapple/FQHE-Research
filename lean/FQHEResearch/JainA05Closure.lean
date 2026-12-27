import FQHEResearch.JainA05Alternant
import FQHEResearch.JainA05RowSpan

/-! Paper I, §9. Exchange projection of the whole differential row
ideal, and closure under multiplication by any symmetric polynomial.
This argument needs no choice of generators of the symmetric ring. -/

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA05Closure
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA05LocalRows
open FQHEResearch.JainA05RowSweep
open FQHEResearch.JainA05RowPermutation
open FQHEResearch.JainA05Alternant
open FQHEResearch.JainA05RowSpan
open FQHEResearch.JainA08Occupation

variable {q p : ℕ} {f : P q}

theorem exchange_mem (hp : 1 ≤ p) (hf : f ∈ rowSpan (chargedVandermonde ^ p)) :
    exchange q p f ∈ U q p := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨r,rfl⟩ := hf
    rw [← localDet_exchange hp]
    exact localDet_mem _ _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul c f _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

theorem U_le_rowSpan (q p : ℕ) :
    U q p ≤ rowSpan (chargedVandermonde ^ p) := by
  apply Submodule.span_le.mpr
  rintro f ⟨r,rfl⟩
  apply Submodule.sum_mem
  intro σ _
  apply Submodule.smul_mem
  exact sweep_mem _ (r ∘ σ)

theorem U_iff (hp : 1 ≤ p) :
    f ∈ U q p ↔ Statistics p f ∧ f ∈ rowSpan (chargedVandermonde ^ p) := by
  refine ⟨fun h => ⟨U_statistics hp h,U_le_rowSpan q p h⟩,?_⟩
  rintro ⟨hstat,hs⟩
  have h := exchange_mem hp hs
  rw [exchange_fixed p hstat] at h
  let m : ℂ := Fintype.card (Equiv.Perm (Fin (q+1)))
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he := (U q p).smul_mem m⁻¹ h
  rwa [inv_smul_smul₀ hm] at he

theorem U_symmetric_mul (hp : 1 ≤ p) (hf : f ∈ U q p)
    (g : P q) (hg : ∀ σ : Equiv.Perm (Fin (q+1)), rename σ g = g) : g*f ∈ U q p := by
  obtain ⟨hstat,hs⟩ := (U_iff hp).mp hf
  refine (U_iff hp).mpr ⟨fun σ => ?_,JainA05RowSpan.mul_mem g hs⟩
  rw [map_mul,hg,hstat,mul_left_comm]

theorem input_multiple (hp : 1 ≤ p) (g : P q) (r : Fin (q+1) → Row) :
    exchange q p (sweepRows (g * chargedVandermonde ^ p) r) ∈ U q p :=
  exchange_mem hp (input_mul_mem g r _)

end FQHEResearch.JainA05Closure

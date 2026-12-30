import FQHEResearch.JainA07Truncation

/-! Formula (99) for the Riesz vector of the three-column functional.
Exchange projection commutes with both ladders, so it can be done
before the finite highest-weight projection. -/

open scoped ComplexConjugate
namespace FQHEResearch.JainA07
open JainA01LocalRieszDirection JainA01HighestProjection
open JainA02PhysicalHilbert JainA02LadderAlgebra JainA02FluxEigen JainA06

variable {M p : ℕ}

def sixSpin (p M : ℕ) := 6*M - 2*sixCut p

theorem six_weight (hM : 5*p+1 ≤ M) :
    weightAt (N:=5) M Finset.univ (sixCut p) = (sixSpin p M:ℂ) := by
  rw [weightAt,Finset.card_univ,Fintype.card_fin,sub_eq_iff_eq_add]
  have h : 6*M = sixSpin p M + 2*sixCut p := by unfold sixSpin sixCut; omega
  exact_mod_cast h

theorem six_absent (hM : M < 5*p+1) : localDirection p M = 0 := by
  by_contra hn
  have h := spin_eq (sixDirection p M) hn
  change sixSpin p M + 2*sixCut p = 6*M at h
  unfold sixCut at h
  omega

theorem projected_mem (hp : 1 ≤ p) (hM : 5*p+1 ≤ M) :
    series (sixSpin p M) (limit p) (seed p M) ∈ statPeak p M := by
  have hf := seed_eigen hp M
  rw [six_weight hM] at hf
  refine ⟨(peak_mem _ _ _).mpr ⟨series_peak hf (seed_stop hp M),?_⟩,
    series_exchange (seed_mem _ _) _ _⟩
  rw [six_weight hM]
  exact series_weight hf _

theorem highest_series (hp : 1 ≤ p) (hM : 5*p+1 ≤ M) :
    localDirection p M = series (sixSpin p M) (limit p) (seed p M) := by
  apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
    (K := statPeak p M) (projected_mem hp hM)
  intro x hx
  have h : up x = 0 := ((peak_mem _ _ x).mp hx.1).1
  rw [inner_sub_left,← series_adjoint,series_fixed h,seed_inner hx.2,rawLocalRiesz_inner,sub_self]

theorem highest_read (hp : 1 ≤ p) (hM : 5*p+1 ≤ M)
    {x : H 5 M} (hx : x ∈ exchangeSpace p M) :
    @inner ℂ _ _ (localDirection p M) x =
      ∑ r ∈ Finset.range (limit p+1), b (sixSpin p M) r * ellLocal p M (block r x) := by
  rw [highest_series hp hM,← series_adjoint,series,inner_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [inner_smul_right,seed_inner (block_exchange hx r)]

end FQHEResearch.JainA07
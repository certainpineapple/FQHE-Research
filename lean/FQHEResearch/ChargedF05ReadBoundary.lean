import FQHEResearch.ChargedF05Eliminate
import FQHEResearch.ChargedF05TwoCenters

/-! At the double pair jet a boundary row must be a singleton. -/

open Equiv
noncomputable section
namespace FQHEResearch.OrbitalWindow
open JainA02RelativeIdeal JainA05LocalRows JainA05RowSweep
open JainA05PairJet JainA05PairSweep JainA05RankStability.Exterior

variable {p n : ℕ}

def derivativeSpan (n p : ℕ) : Submodule ℂ (P n) :=
  Submodule.span ℂ {f | ∃ r : Fin (n+1) → Row, ∃ i j,
    r i = exactRow p j ∧ f = sweepRows (input p) r}

theorem boundary_term (r : Fin (n+5) → Row) (σ : Perm (Fin (n+5)))
    (i : Fin (n+5)) (j : ℕ) (hi : r i = exactRow p j) :
    (JainA05PairSum.weight p 0 r σ * left p 1 (tail (r ∘ σ) 0) *
      right 1 (tail (r ∘ σ) 1)) • sweepRows (input p) (tail (tail (r ∘ σ))) ∈
      derivativeSpan n p := by
  obtain ⟨a,rfl⟩ := σ.surjective i
  have h₀ := exact_pair p j 0 (by simp [quad])
  have h₁ := exact_pair p j 1 (by simp [quad])
  cases a using Fin.cases with
  | zero => simp [JainA05PairSum.weight,hi,h₀.1]
  | succ a =>
    cases a using Fin.cases with
    | zero =>
      rw [Fin.succ_zero_eq_one] at hi
      simp [JainA05PairSum.weight,hi,h₀.2]
    | succ a =>
      cases a using Fin.cases with
      | zero =>
        have hz : tail (r ∘ σ) 0 = exactRow p j := hi
        simp [hz,h₁.1]
      | succ a =>
        cases a using Fin.cases with
        | zero =>
          have hz : tail (r ∘ σ) 1 = exactRow p j := hi
          simp [hz,h₁.2]
        | succ a =>
          apply Submodule.smul_mem
          exact Submodule.subset_span ⟨tail (tail (r ∘ σ)),a,j,hi,rfl⟩

theorem read_boundary (hp : 1 ≤ p) :
    boundary (n+4) p ≤ (derivativeSpan n p).comap (readPairs p) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨r,i,j,hi,rfl⟩
  change readPairs p (localDet p r) ∈ derivativeSpan n p
  rw [readPairs_det hp]
  apply Submodule.smul_mem
  exact Submodule.sum_mem _ (fun σ _ => boundary_term r σ i j hi)

theorem read_grade (hp : 1 ≤ p) {f : P (n+4)} (hf : f ∈ U (n+4) p)
    (hg : MvPolynomial.IsHomogeneous f (target p (n+5))) :
    readPairs p f ∈ derivativeSpan n p :=
  read_boundary hp (grade_le_boundary hp (by omega) ⟨hf,hg⟩)

end FQHEResearch.OrbitalWindow

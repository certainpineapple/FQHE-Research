import FQHEResearch.ChargedB04TrimerOrder

namespace FQHEResearch.SingleQP
open MvPolynomial PowerQP

open JainA02FluxBasis

/-- B02 constructs all the bounded lifts for a specified effective
flux. Its auxiliary counts n′ = m+3 and d′ = 1 give exactly m+5
third-shell orbitals. This choice does not change the electron count. -/
theorem rows_exists (s m : ℕ) :
    ∃ U V W : Label m → Polynomial ℂ, PhysicalRows (s*slots m) m U V W := by
  have h := physicalRows_exists (s*slots m) (m+3) 1 le_rfl (by omega)
    (c:=m+1+1) (by omega)
  simpa only [show m+3-2-1=m by omega,show m+3+3-1=m+5 by omega] using h

theorem orbital_mem (s m : ℕ) (U V W : Label m → Polynomial ℂ) (j : Third m) :
    orbital s m U V W j ∈ FluxSpace (slots m) (flux s m) := by
  unfold orbital actualProjection
  apply Submodule.sum_mem
  intro r _
  by_cases hz : integralCoeff s m U V W (tensor m j) r = 0
  · rw [hz,map_zero]
    exact Submodule.zero_mem _
  · intro i
    rw [degreeOf_monomial_eq _ _ hz]
    exact Nat.le_of_lt_succ (r i).isLt

theorem project_mem (s m : ℕ) (U V W : Label m → Polynomial ℂ) (f : Index m → ℂ) :
    project s m U V W f ∈ FluxSpace (slots m) (flux s m) := by
  rw [project_sum]
  exact Submodule.sum_mem _ (fun S _=>Submodule.smul_mem _ _ (orbital_mem s m U V W _))

noncomputable def fluxState (s m : ℕ) (U V W : Label m → Polynomial ℂ) (f : Index m → ℂ) :
    FluxSpace (slots m) (flux s m) := ⟨_, project_mem s m U V W f⟩

end FQHEResearch.SingleQP

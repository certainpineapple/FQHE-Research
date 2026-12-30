import FQHEResearch.ChargedB05Coherence
import FQHEResearch.ChargedB05Integral

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows Polynomial PowerQP JainA02FluxBasis

variable {p m q : ℕ}

noncomputable def promoted (p m : ℕ) (R : Fin (q+1) → Row) (i : Fin (q+1)) :=
  Function.update (lift ∘ R) i (promote (p*q) m (R i))

theorem promoted_physical (T : Fin q → Row) (ht : ∀ i, InK (p*q) m (T i))
    (i j : Fin (q+1)) : Physical (p*q) m (promoted p m (head (e m) T) i j) := by
  by_cases h : j=i
  · subst j
    rw [promoted,Function.update_self]
    cases i using Fin.cases with
    | zero =>
      rw [head_zero,promote_e]
      have hz : (0 : Row) ∈ Shell p m q := Submodule.zero_mem _
      exact low_physical hz
    | succ k =>
      rw [head_succ]
      exact (ht k).promote_physical
  · rw [promoted,Function.update_of_ne h,Function.comp_apply]
    exact low_physical (head_low (p:=p) (q:=q) (m:=m) (e_low _ le_rfl)
      (fun k=>(ht k).low) j)

/-- A literal simultaneous set of occupation amplitudes, one occupied
wedge for each original row position. The common normalization is
independent of that position. -/
theorem coherent_integral (T : Fin q → Row) (ht : ∀ i, InK (p*q) m (T i)) :
    ∃ F G H : Fin (q+1) → Fin (q+1) → ℂ[X],
    (∀ i,Represents (p*q) m (promoted p m (head (e m) T) i) (F i) (G i) (H i)) ∧
    normFactor p m q • (∑ i, actualProjection p m (F i) (G i) (H i) (occupied q)) =
      coherent p m (head (e m) T) := by
  choose F G H h using fun i=>spinors _ (promoted_physical T ht i)
  refine ⟨F,G,H,h,?_⟩
  rw [Finset.smul_sum,coherent]
  exact Finset.sum_congr rfl fun i _=>integral_alt _ _ _ _ (h i)

theorem coherent_flux (T : Fin q → Row) (ht : ∀ i, InK (p*q) m (T i)) :
    coherent p m (head (e m) T) ∈ FluxSpace q (p*q+m) :=
  Submodule.sum_mem _ fun i _=>alt_flux _ (promoted_physical T ht i)

theorem ordinary_flux (hp : 1 ≤ p) (hm : m+4 ≤ q+1) :
    ordinary p m q ≤ FluxSpace q (p*q+m) := by
  apply ordinary_le hp hm
  intro R hR
  rw [←alt_lift]
  exact alt_flux _ fun i=>low_physical (hR i)

/-- C.3 by a different route. B.14 reduces the flux cap to a sum of
actual three-level projections and ordinary bounded two-level images.
This avoids any assumption of cancellation among unbounded terms. -/
theorem theta_flux (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (hm' : 1 ≤ m)
    (T : Fin q → Row) (ht : ∀ i, InK (p*q) m (T i)) :
    theta p m T ∈ FluxSpace q (p*q+m) := by
  have h := ordinary_flux hp hm (coherent_mod hp hm hm' T ht)
  simpa using Submodule.sub_mem _ (coherent_flux T ht) h

end FQHEResearch.Exciton

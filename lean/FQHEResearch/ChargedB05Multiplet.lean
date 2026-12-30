import FQHEResearch.ChargedB05Irreducible
import FQHEResearch.ChargedB05Parent
import FQHEResearch.ChargedB05Branches

namespace FQHEResearch.Exciton
open JainA02PhysicalHilbert JainA02RelativeIdeal JainA01OriginalHamiltonian
open JainA09Invariant JainA02AngularProjector JainA02CasimirSector

variable {p m q J : ℕ} {x : H q (p*q+m)} {g : ℕ → ℝ} {g₆ : ℝ}

def ZeroMode (p : ℕ) (g : ℕ → ℝ) (g₆ : ℝ) {M : ℕ} (v : H q M) : Prop :=
  JainA08Occupation.Statistics p (polynomial q M v) ∧ originalH p g g₆ v = 0

theorem admitted_zero (hp : 1 ≤ p) (hn : 6 < q+1)
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg₆ : 0 < g₆)
    (v : H q (p*q+m)) (hv : v ∈ admitted p m q) : ZeroMode p g g₆ v := by
  obtain ⟨f,rfl⟩ := (physicalEquiv _ _).surjective v
  rw [admitted,Submodule.mem_comap,polynomial_eq] at hv
  rw [ZeroMode,polynomial_eq]
  exact U_original hp hn f hv g g₆ hg hg₆

/-- J is twice the angular momentum. Every vector of this irreducible
subspace has the required exchange symmetry and zero original energy. -/
structure Multiplet (p m J : ℕ) (g : ℕ → ℝ) (g₆ : ℝ) (f : P q)
    (x : H q (p*q+m)) : Prop where
  peak : Peak p m J x
  representative : f - polynomial q (p*q+m) x ∈ ordinary p m q
  dimension : Module.finrank ℂ (band p m J x) = J+1
  spin : ∀ v ∈ band p m J x, angularCasimir Finset.univ v = ((J:ℂ)*(J+2)) • v
  stable : Invariant Finset.univ (band p m J x)
  irreducible : ∀ V ≤ band p m J x, Invariant Finset.univ V → V = ⊥ ∨ V = band p m J x
  extra : band p m J x ≤ (sector p m q)ᗮ
  zero : ∀ v ∈ band p m J x, ZeroMode p g g₆ v

theorem HasPeak.multiplet {f : P q} (hf : HasPeak p m J f)
    (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (hn : 6 < q+1)
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg₆ : 0 < g₆) :
    ∃ x, Multiplet p m J g g₆ f x := by
  obtain ⟨x,hx,h⟩ := hf
  refine ⟨x,hx,h,hx.band_dimension,hx.band_casimir,hx.band_invariant,hx.band_irreducible,
    band_le (sector_orthogonal hp hm).2.1 hx.extra,?_⟩
  intro v hv
  exact admitted_zero hp hn hg hg₆ v
    (band_le (physical_stable _ (U_axis p m q)).2.1 hx.mem hv)

end FQHEResearch.Exciton

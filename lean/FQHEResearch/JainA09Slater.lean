import FQHEResearch.JainA09Subsets
import FQHEResearch.JainA08Orbit
import FQHEResearch.JainA05RankStabilityGrade
import FQHEResearch.JainA02FluxBasis

/-! Paper I, §28. One alternating orbit sum per strictly increasing
tuple of exponents of the prescribed weight. -/

open MvPolynomial
namespace FQHEResearch.JainA09Slater
open FQHEResearch
open JainA09Subsets JainA08Orbit JainA08Occupation JainA02RelativeIdeal
open JainA05RankStability.Exterior JainA02FluxBasis

variable {n M t : ℕ}

abbrev Slater (n M t : ℕ) := ↥(states (M+1) n t)

def levels (d : Fin n →₀ ℕ) := Finset.univ.image d

noncomputable def powers (s : Slater n M t) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (s.val.orderEmbOfFin ((states_iff _ _ _ _).mp s.prop).2.1)

theorem powers_inj (s : Slater n M t) : Function.Injective (powers s) :=
  (s.val.orderEmbOfFin ((states_iff _ _ _ _).mp s.prop).2.1).injective

theorem levels_powers (s : Slater n M t) : levels (powers s) = s.val := by
  ext a
  rw [levels,Finset.mem_image]
  simp only [Finset.mem_univ,true_and]
  change a ∈ Set.range (s.val.orderEmbOfFin ((states_iff _ _ _ _).mp s.prop).2.1) ↔ _
  rw [Finset.range_orderEmbOfFin,Finset.mem_coe]

theorem levels_perm (σ : Equiv.Perm (Fin n)) (d : Fin n →₀ ℕ) :
    levels (Finsupp.mapDomain σ d) = levels d := by
  ext a
  simp only [levels,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨j,rfl⟩ := σ.surjective i
    exact ⟨j,(Finsupp.mapDomain_apply σ.injective d j).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨σ i,Finsupp.mapDomain_apply σ.injective d i⟩

theorem powers_perm (s : Slater n M t) (d : Fin n →₀ ℕ) (hd : Function.Injective d)
    (hs : levels d = s.val) : ∃ σ : Equiv.Perm (Fin n), Finsupp.mapDomain σ d = powers s := by
  have h (i) : ∃ j, powers s j = d i := by
    have hm : d i ∈ levels (powers s) := by
      rw [levels_powers,← hs]
      exact Finset.mem_image_of_mem d (Finset.mem_univ i)
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hm
    exact ⟨j,he⟩
  choose f hf using h
  have hi : Function.Injective f := fun i j e =>
    hd ((hf i).symm.trans ((congrArg (powers s) e).trans (hf j)))
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  refine ⟨σ,?_⟩
  ext j
  obtain ⟨i,rfl⟩ := σ.surjective j
  rw [Finsupp.mapDomain_apply σ.injective]
  exact (hf i).symm

theorem orbit_support (s : Slater n M t) {d : Fin n →₀ ℕ}
    (h : coeff d (orbit 2 (powers s)) ≠ 0) :
    levels d = s.val ∧ Function.Injective d := by
  by_contra hn
  apply h
  rw [orbit,coeff_sum]
  apply Finset.sum_eq_zero
  intro σ _
  have he : Finsupp.mapDomain σ (powers s) ≠ d := by
    intro hσ
    exact hn ⟨by rw [← hσ,levels_perm,levels_powers],
      fermion_injective (by decide) (by decide) (orbit_statistics _ _) h⟩
  simp [coeff_smul,rename_monomial,coeff_monomial,he,Ne.symm he]

theorem orbit_flux (s : Slater (n+1) M t) : orbit 2 (powers s) ∈ FluxSpace n M := by
  intro i
  rw [degreeOf_le_iff]
  intro d hd
  have hh := (orbit_support s (mem_support_iff.mp hd)).1
  have hm : d i ∈ s.val := hh ▸ Finset.mem_image_of_mem d (Finset.mem_univ i)
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (((states_iff _ _ _ _).mp s.prop).1 hm))

theorem orbit_grade (s : Slater n M t) : IsHomogeneous (orbit 2 (powers s)) t := by
  intro d hd
  obtain ⟨hh,hi⟩ := orbit_support s hd
  apply (congrFun Finsupp.degree_eq_weight_one d).symm.trans
  have h := ((states_iff _ _ _ _).mp s.prop).2.2
  rw [← hh,levels,Finset.sum_image hi.injOn] at h
  rw [degree_eq_sum]
  exact h

end FQHEResearch.JainA09Slater

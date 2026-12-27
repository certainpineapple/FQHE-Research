import FQHEResearch.JainA08Orbit

/-! Paper I, §21. The span of the squeezed basis is exactly the
fixed-statistics space supported on the allowed labelled monomials. -/

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA08Orbit
open FQHEResearch.JainA08Occupation

variable {n : ℕ}

noncomputable def orbitalSpace (p : ℕ) (r : Fin n → ℕ) :
    Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
  Submodule.span ℂ {f | ∃ d, Allowed p r d ∧ orbit p d = f}

theorem orbitalSpace_iff (p : ℕ) (r : Fin n → ℕ) (f : MvPolynomial (Fin n) ℂ) :
    f ∈ orbitalSpace p r ↔ Statistics p f ∧ Supported p r f := by
  classical
  constructor
  · intro h
    unfold orbitalSpace at h
    induction h using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨d,hd,rfl⟩ := hf
      exact ⟨orbit_statistics _ _,orbit_supported p r hd⟩
    | zero =>
      exact ⟨fun σ => by simp,fun _ hd => False.elim (hd (by simp))⟩
    | add f g _ _ hf hg =>
      refine ⟨fun σ => by rw [map_add,hf.1 σ,hg.1 σ,mul_add],?_⟩
      intro d hd
      by_cases h : MvPolynomial.coeff d f = 0
      · rw [coeff_add,h,zero_add] at hd
        exact hg.2 d hd
      · exact hf.2 d h
    | smul c f _ hf =>
      refine ⟨fun σ => ?_,fun d hd => hf.2 d ?_⟩
      · rw [map_smul,hf.1 σ,mul_smul_comm]
      · intro h
        exact hd (by rw [coeff_smul,h,smul_zero])
  · rintro ⟨hstat,hs⟩
    let m : ℂ := Fintype.card (Equiv.Perm (Fin n))
    have hm : m ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h : m • f ∈ orbitalSpace p r := by
      unfold m
      rw [← orbit_expansion p hstat]
      apply Submodule.sum_mem
      intro d hd
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨d,hs d (mem_support_iff.mp hd),rfl⟩
    have he := (orbitalSpace p r).smul_mem m⁻¹ h
    rwa [inv_smul_smul₀ hm] at he

end FQHEResearch.JainA08Orbit

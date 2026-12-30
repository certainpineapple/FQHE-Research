import FQHEResearch.ChargedB06Raising
import FQHEResearch.JainA02FluxBasis

/-! Recover the symmetric polynomial of B.29, including all permuted
monomials with their literal coefficients. -/

open MvPolynomial
namespace FQHEResearch.ChargedB06
open JainA02RelativeIdeal JainA02FluxBasis JainA02PhysicalAdjoint

variable {n f D : ℕ}

noncomputable def chart (n f : ℕ) : (ℕ → ℂ) →ₗ[ℂ] P n :=
  (FluxSpace n f).subtype.comp (vectorPoly.comp
    (LinearMap.pi fun a : Config n f => LinearMap.proj (word (configExponent a))))

theorem chart_flux (c : ℕ → ℂ) : chart n f c ∈ FluxSpace n f :=
  (vectorPoly (fun a : Config n f => c (word (configExponent a)))).property

theorem chart_coeff (hn : n+1 < 16) {c : ℕ → ℂ}
    (hz : ∀ k ∉ labels (n+1) f D 0, c k = 0) (a : Fin (n+1) →₀ ℕ) :
    coeff a (chart n f c) = c (word a) := by
  by_cases ha : ∃ i : Config n f, configExponent i = a
  · obtain ⟨i,rfl⟩ := ha
    exact congrFun (coeff_vectorPoly (fun j : Config n f => c (word (configExponent j)))) i
  · have h0 : coeff a (chart n f c) = 0 :=
      not_ne_iff.mp (fun h => ha (support_config ⟨_,chart_flux c⟩ _ h))
    rw [h0, hz]
    rw [word_mem_labels hn]
    intro h
    exact ha ⟨fun i => ⟨a i, Nat.lt_succ_of_le (h.bound i).2⟩, by ext; rfl⟩

theorem chart_injective {c : ℕ → ℂ}
    (hz : ∀ k ∉ labels (n+1) f D 0, c k = 0) (hn : n+1 < 16)
    (he : chart n f c = 0) : c = 0 := by
  funext k
  by_cases hk : k ∈ labels (n+1) f D 0
  · obtain ⟨a,ha,rfl⟩ := mem_labels.mp hk
    have hh := chart_coeff hn hz (Finsupp.equivFunOnFinite.symm a)
    rw [he, coeff_zero] at hh
    exact hh.symm
  · exact hz _ hk

theorem coeff_permute (v : P n) (σ : Equiv.Perm (Fin (n+1))) (a : Fin (n+1) → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm (a ∘ σ)) (rename σ.symm v) =
      coeff (Finsupp.equivFunOnFinite.symm a) v := by
  have he : Finsupp.equivFunOnFinite.symm (a ∘ σ) =
      Finsupp.mapDomain σ.symm (Finsupp.equivFunOnFinite.symm a) := by
    ext i
    obtain ⟨j,rfl⟩ := σ.symm.surjective i
    rw [Finsupp.mapDomain_apply σ.symm.injective]
    exact congrArg a (σ.apply_symm_apply j)
  rw [he, coeff_rename_mapDomain _ σ.symm.injective]

theorem chart_symmetric {c : ℕ → ℂ} (hz : ∀ k ∉ labels (n+1) f D 0, c k = 0)
    (hn : n+1 < 16) (σ : Equiv.Perm (Fin (n+1))) :
    rename σ (chart n f c) = chart n f c := by
  ext a
  have he := coeff_permute (chart n f c) σ.symm (a ∘ σ)
  rw [Equiv.symm_symm, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at he
  rw [show Finsupp.equivFunOnFinite.symm (⇑a) = a by ext; rfl] at he
  rw [he, chart_coeff hn hz, chart_coeff hn hz]
  exact congrArg c (word_permute a σ)

end FQHEResearch.ChargedB06

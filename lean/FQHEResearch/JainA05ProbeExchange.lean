import FQHEResearch.JainA05DetectorAction
import FQHEResearch.JainA08Orbit

/-! Paper I, §12. Independent permutations inside the disjoint
triples change the detector by precisely the physical character.
In particular the two signs cancel for every contributing summand. -/

open MvPolynomial Equiv
namespace FQHEResearch.JainA05ProbeExchange
open JainA05Detector JainA02RelativeIdeal JainA08Orbit

variable {q p : ℕ}

noncomputable def shuffle (τ : Choices q) : Perm (Fin (ambient q+1)) :=
  (slots q).permCongr (Equiv.prodCongrRight τ)

@[simp] theorem shuffle_slot (τ : Choices q) (i : Fin (q+1)) (j : Fin 3) :
    shuffle τ (slot i j) = slot i (τ i j) := by
  change slots q (Equiv.prodCongrRight τ ((slots q).symm (slots q (i,j)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem centers_fixed (w : Fin (q+1) → ℂ) (τ : Choices q) :
    centers w ∘ shuffle τ = centers w := by
  funext a
  obtain ⟨⟨i,j⟩,rfl⟩ := (slots q).surjective a
  change centers w (shuffle τ (slot i j)) = centers w (slot i j)
  rw [shuffle_slot,centers_slot,centers_slot]

theorem character_shuffle (p : ℕ) (τ : Choices q) :
    character p (shuffle τ) = weight p τ := by
  rw [character,shuffle,Perm.sign_permCongr,Perm.sign_prodCongrRight,Units.coe_prod,
    Int.cast_prod,← Finset.prod_pow]
  rfl

theorem weight_mul (p : ℕ) (σ τ : Choices q) :
    weight p (σ*τ) = weight p σ * weight p τ := by
  simp only [weight,Pi.mul_apply,map_mul,Units.val_mul,Int.cast_mul,mul_pow,
    Finset.prod_mul_distrib]

theorem exponent_transport (p : ℕ) (σ τ : Choices q) :
    Finsupp.mapDomain (shuffle τ) (exponent p (σ*τ)) = exponent p σ := by
  ext a
  obtain ⟨b,rfl⟩ := (shuffle τ).surjective a
  rw [Finsupp.mapDomain_apply (shuffle τ).injective]
  obtain ⟨⟨i,j⟩,rfl⟩ := (slots q).surjective b
  change exponent p (σ*τ) (slot i j) = exponent p σ (shuffle τ (slot i j))
  rw [shuffle_slot,exponent_slot,exponent_slot]
  rfl

theorem coeff_shuffle (p : ℕ) (w : Fin (q+1) → ℂ) (σ τ : Choices q)
    (F : P (ambient q)) :
    coeff (exponent p σ) (shift (centers w) (rename (shuffle τ) F)) =
      coeff (exponent p (σ*τ)) (shift (centers w) F) := by
  rw [shift_rename,centers_fixed,← exponent_transport p σ τ]
  exact coeff_rename_mapDomain _ (shuffle τ).injective _ _

theorem detector_shuffle (p : ℕ) (w : Fin (q+1) → ℂ) (τ : Choices q)
    (F : P (ambient q)) :
    detector p w (rename (shuffle τ) F) =
      character p (shuffle τ) * detector p w F := by
  rw [detector_apply,detector_apply,Finset.mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight τ)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [coeff_shuffle]
  change _ = _ * (weight p (σ*τ) * coeff (exponent p (σ*τ)) (shift (centers w) F))
  rw [weight_mul,← character_shuffle p τ,← mul_assoc,mul_left_comm _ (weight p σ),
    character_square,mul_one]

end FQHEResearch.JainA05ProbeExchange

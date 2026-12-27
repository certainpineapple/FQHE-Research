import FQHEResearch.PairedH01Local

open scoped BigOperators
namespace FQHEResearch.PairedH01
open MvPolynomial
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA01PhysicalRiesz
open FQHEResearch.JainA01HighestProjection
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA01SpectatorTensor
open FQHEResearch.JainA01SpectatorAdjoint
open FQHEResearch.JainA01SpectatorLadders
open FQHEResearch.JainA01SpectatorRaising
open FQHEResearch.JainA01DirectionalQ
open FQHEResearch.JainA02LadderAlgebra
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02RelativeIdeal

variable {n M : ℕ} {J : Type*} [Fintype J]

attribute [local instance] Classical.typeDecidableEq

/-- Include every descendant of the local Riesz vector and the
entire spectator Hilbert space, as in the spherical A01 projector. -/
noncomputable def forbidden (e : Fin (n+1) ≃ Fin 6 ⊕ J) (p M : ℕ) (t : Parameter) :
    Submodule ℂ (H n M) :=
  Submodule.span ℂ {x | ∃ (v : J → Fin (M+1)) (r : ℕ),
    x = spectatorLiftH e v (descent (transport (lowerFlux Finset.univ)) r (direction p M t))}

noncomputable def penalty (e : Fin (n+1) ≃ Fin 6 ⊕ J) (p M : ℕ) (t : Parameter) :
    H n M →ₗ[ℂ] H n M :=
  let K := forbidden e p M t
  K.subtype.comp K.orthogonalProjection.toLinearMap

theorem penalty_zero (e : Fin (n+1) ≃ Fin 6 ⊕ J) (p M : ℕ) (t : Parameter) (x : H n M) :
    penalty e p M t x = 0 ↔ ∀ (v : J → Fin (M+1)) (r : ℕ),
      @inner ℂ _ _ (descent (transport (lowerFlux Finset.univ)) r (direction p M t))
        (spectatorExtractH e v x) = 0 := by
  change ((forbidden e p M t).orthogonalProjection x : H n M) =
    ((0 : forbidden e p M t) : H n M) ↔ _
  rw [← Subtype.ext_iff, Submodule.orthogonalProjection_eq_zero_iff]
  constructor
  · intro hx v r
    have hm : spectatorLiftH e v (descent (transport (lowerFlux Finset.univ)) r
        (direction p M t)) ∈ forbidden e p M t := Submodule.subset_span ⟨v,r,rfl⟩
    have h := (Submodule.mem_orthogonal _ _).mp hx _ hm
    rw [spectatorLiftH_inner] at h
    exact (mul_eq_zero.mp h).resolve_left (spectatorWeight_ne v)
  · intro hx
    apply (Submodule.mem_orthogonal _ _).mpr
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v,r,rfl⟩ := hy
      rw [spectatorLiftH_inner, hx v r, mul_zero]
    | zero => exact inner_zero_left _
    | add y z _ _ hy hz => rw [inner_add_left,hy,hz,add_zero]
    | smul a y _ hy => rw [inner_smul_left,hy,mul_zero]

theorem penalty_iff (e : Fin (n+1) ≃ Fin 6 ⊕ J) (p : ℕ) (hp : 0 < p) (t : Parameter)
    (f : FluxSpace n M) (hR : raiseFlux Finset.univ f = 0)
    (hpar : ∀ σ : Equiv.Perm (Fin (n+1)), rename σ f.val =
      (((Equiv.Perm.sign σ : ℤ) : P n)^(p-1))*f.val)
    (hhigh : physicalEquiv n M f ∈ highRelativeSpan (clusterSet e) (sixCut p)) :
    penalty e p M t (physicalEquiv n M f) = 0 ↔
      ∀ v : J → Fin (M+1), localRow p M t (spectatorExtractH e v (physicalEquiv n M f)) = 0 := by
  rw [penalty_zero]
  have he (v : J → Fin (M+1)) :=
    direction_inner p M hp t _ (extracted_exchange e p M f hpar v)
      (spectatorExtract_high e v _ _ hhigh)
  constructor
  · intro hx v
    rw [← he v]
    exact hx v 0
  · intro hx v r
    induction r generalizing v with
    | zero => exact (he v).trans (hx v)
    | succ r ih =>
      rw [descent, ← transport_raise_adjoint, local_raiseH_of_global_singlet e v f hR,
        inner_neg_right]
      simp only [inner_sum, inner_smul_right, ih, mul_zero, Finset.sum_const_zero, neg_zero]

theorem penalty_expectation (e : Fin (n+1) ≃ Fin 6 ⊕ J) (p : ℕ) (t : Parameter) (x : H n M) :
    (@inner ℂ _ _ x (penalty e p M t x)).re = ‖penalty e p M t x‖^2 := by
  let K := forbidden e p M t
  let y := penalty e p M t x
  have hy : y ∈ K := (K.orthogonalProjection x).prop
  have hz : x-y ∈ Kᗮ := K.sub_orthogonalProjection_mem_orthogonal x
  have h := (Submodule.mem_orthogonal K (x-y)).mp hz y hy
  have h' : @inner ℂ _ _ (x-y) y = 0 := by
    simpa only [inner_conj_symm, map_zero] using congrArg (starRingEnd ℂ) h
  change (@inner ℂ _ _ x y).re = ‖y‖^2
  conv_lhs => rw [show x = (x-y)+y by abel]
  rw [inner_add_left, h', zero_add, inner_self_eq_norm_sq_to_K]
  first
  | rfl
  | norm_num [pow_two, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]

end FQHEResearch.PairedH01

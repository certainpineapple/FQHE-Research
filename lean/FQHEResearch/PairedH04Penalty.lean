import FQHEResearch.PairedH04Taylor

open scoped BigOperators
namespace FQHEResearch.PairedH04
open MvPolynomial
open FQHEResearch.PairedH01
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA01LocalStatistics
open FQHEResearch.JainA01PhysicalPermutations
open FQHEResearch.JainActualPartial
open FQHEResearch.JainA02GlobalRaise

variable {n : ℕ} {ι : Type} (F : ι → Module.Dual ℂ (P n)) (M : ℕ)

/-- Projector normalization for one ordered cluster, with the
spectator basis retained in full. -/
noncomputable def penaltyAt (σ : Equiv.Perm (Fin (n+1))) : H n M →ₗ[ℂ] H n M :=
  let K := (passAt F M σ)ᗮ
  K.subtype.comp K.orthogonalProjection.toLinearMap

theorem penaltyAt_zero (σ : Equiv.Perm (Fin (n+1))) (x : H n M) :
    penaltyAt F M σ x = 0 ↔ x ∈ passAt F M σ := by
  let K := (passAt F M σ)ᗮ
  change (K.orthogonalProjection x : H n M) = ((0 : K) : H n M) ↔ _
  rw [← Subtype.ext_iff,Submodule.orthogonalProjection_eq_zero_iff]
  exact Iff.of_eq (congrArg (fun S : Submodule ℂ (H n M) => x ∈ S)
    (Submodule.orthogonal_orthogonal _))

theorem penaltyAt_expectation (σ : Equiv.Perm (Fin (n+1))) (x : H n M) :
    (@inner ℂ _ _ x (penaltyAt F M σ x)).re = ‖penaltyAt F M σ x‖^2 := by
  let K := (passAt F M σ)ᗮ
  let y := penaltyAt F M σ x
  have hy : y ∈ K := (K.orthogonalProjection x).prop
  have hz : x-y ∈ Kᗮ := K.sub_orthogonalProjection_mem_orthogonal x
  have h := (Submodule.mem_orthogonal K (x-y)).mp hz y hy
  have h' : @inner ℂ _ _ (x-y) y = 0 := by
    simpa only [inner_conj_symm, map_zero] using congrArg (starRingEnd ℂ) h
  change (@inner ℂ _ _ x y).re = ‖y‖^2
  conv_lhs => rw [show x = (x-y)+y by abel]
  rw [inner_add_left,h',zero_add,inner_self_eq_norm_sq_to_K]
  first | rfl | norm_num [pow_two,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]

/-- Positive sum over all relabellings. Repetition of the same
cluster only changes its positive weight in the exchange sector. -/
noncomputable def contact : H n M →ₗ[ℂ] H n M :=
  ∑ σ : Equiv.Perm (Fin (n+1)), penaltyAt F M σ

theorem contact_expectation (x : H n M) :
    (@inner ℂ _ _ x (contact F M x)).re =
      ∑ σ : Equiv.Perm (Fin (n+1)), ‖penaltyAt F M σ x‖^2 := by
  simp only [contact,LinearMap.sum_apply,inner_sum,Complex.re_sum,penaltyAt_expectation]

theorem contact_zero (x : H n M) :
    contact F M x = 0 ↔ ∀ σ, x ∈ passAt F M σ := by
  constructor
  · intro hx σ
    have h := contact_expectation F M x
    rw [hx,inner_zero_right,Complex.zero_re] at h
    have he := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun τ => ‖penaltyAt F M τ x‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ σ)
    rw [← h] at he
    exact (penaltyAt_zero _ _ _ _).mp (norm_eq_zero.mp
      (pow_eq_zero (le_antisymm he (sq_nonneg _))))
  · intro h
    simp only [contact,LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun σ _ => (penaltyAt_zero _ _ _ _).mpr (h σ)

theorem contact_positive (x : H n M) (hx : contact F M x ≠ 0) :
    0 < (@inner ℂ _ _ x (contact F M x)).re := by
  rw [contact_expectation]
  apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
  by_contra! h
  apply hx
  rw [contact_zero]
  intro σ
  apply (penaltyAt_zero _ _ _ _).mp
  exact norm_eq_zero.mp (pow_eq_zero (le_antisymm (h σ (Finset.mem_univ σ)) (sq_nonneg _)))

theorem contact_iff {p : ℕ} (f : FluxSpace n M) (hr : globalRaise f.val = 0)
    (hpar : ∀ σ : Equiv.Perm (Fin (n+1)), rename σ f.val =
      (((Equiv.Perm.sign σ : ℤ) : P n)^(p-1))*f.val) :
    contact F M (physicalEquiv _ _ f) = 0 ↔ ∀ i, F i f.val = 0 := by
  rw [contact_zero,pass_iff F f hr hpar]

end FQHEResearch.PairedH04

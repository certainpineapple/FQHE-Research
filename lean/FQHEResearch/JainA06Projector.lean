import FQHEResearch.JainA06Frame
import FQHEResearch.JainA06Span

/-! Physical orthogonal projection onto one descending multiplet tensored
with the spectator space. Its orthogonal complement is specified on the
complete spectator coefficient basis, in the physical sphere metric. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation

variable {N k M : ℕ} {J : Type*}
  (e : Fin (N+1) ≃ Fin (k+1) ⊕ J) (q : Direction k M)

noncomputable def passSpace : Submodule ℂ (H N M) :=
  ⨅ v : J → Fin (M+1), (excluded (fun _ : Unit => q))ᗮ.comap (sliceH e v)

noncomputable def projector : H N M →ₗ[ℂ] H N M :=
  (passSpace e q)ᗮ.subtype.comp (passSpace e q)ᗮ.orthogonalProjection.toLinearMap

theorem projector_zero_iff (x : H N M) :
    projector e q x = 0 ↔ ∀ v, Pass q (sliceH e v x) := by
  change ((passSpace e q)ᗮ.orthogonalProjection x : H N M) =
    ((0:(passSpace e q)ᗮ):H N M) ↔ _
  rw [← Subtype.ext_iff,Submodule.orthogonalProjection_eq_zero_iff,
    Submodule.orthogonal_orthogonal]
  simp only [passSpace,Submodule.mem_iInf,Submodule.mem_comap,excluded_orthogonal,forall_const]

theorem projector_positive (x : H N M) :
    (@inner ℂ _ _ x (projector e q x)).re = ‖projector e q x‖^2 := by
  let K := (passSpace e q)ᗮ
  let y := projector e q x
  have hy : y ∈ K := (K.orthogonalProjection x).prop
  have hz : x-y ∈ Kᗮ := K.sub_orthogonalProjection_mem_orthogonal x
  have h := (Submodule.mem_orthogonal K (x-y)).mp hz y hy
  have ht : @inner ℂ _ _ (x-y) y = 0 := by
    simpa only [inner_conj_symm,map_zero] using congrArg (starRingEnd ℂ) h
  change (@inner ℂ _ _ x y).re = ‖y‖^2
  conv_lhs => rw [show x = (x-y)+y by abel]
  rw [inner_add_left,ht,zero_add,inner_self_eq_norm_sq_to_K]
  change ((‖y‖ : ℂ)^2).re = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

/-- Each actual subset occurs once. -/
noncomputable def onSubset (q : Direction k M) (S : Finset (Fin (N+1))) :
    H N M →ₗ[ℂ] H N M :=
  if h : S.card = k+1 then projector (frame S h) q else 0

theorem subset_zero_iff (S : Finset (Fin (N+1))) (x : H N M) :
    onSubset q S x = 0 ↔ ∀ h : S.card = k+1, ∀ v, Pass q (sliceH (frame S h) v x) := by
  by_cases h : S.card = k+1
  · rw [onSubset,dif_pos h,projector_zero_iff]
    exact ⟨fun H _ => H,fun H => H h⟩
  · simp [onSubset,h]

theorem subset_positive (S : Finset (Fin (N+1))) (x : H N M) :
    (@inner ℂ _ _ x (onSubset q S x)).re = ‖onSubset q S x‖^2 := by
  unfold onSubset
  split
  · exact projector_positive _ _ _
  · simp

theorem six_subset_iff (p : ℕ) (S : Finset (Fin (N+1))) (x : H N M) :
    onSubset (sixDirection p M) S x = 0 ↔ JainA01OriginalHamiltonian.QAt p S x = 0 := by
  unfold onSubset JainA01OriginalHamiltonian.QAt
  by_cases h : S.card = 6
  · rw [dif_pos h,dif_pos h,projector_zero_iff,JainA01DirectionalQ.directionalQ_zero_iff]
    rfl
  · rw [dif_neg h,dif_neg h]

end FQHEResearch.JainA06

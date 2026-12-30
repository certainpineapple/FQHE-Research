import FQHEResearch.ChargedB03Frame
import FQHEResearch.JainA06ShellSlices

/-! Evaluating the spectator variables and moving the center.
The charged state is kept at its actual one-particle cutoff. -/

open MvPolynomial
namespace FQHEResearch.SingleHole.Six
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02PhysicalHilbert
open JainA02PhysicalAdjoint JainA01OriginalHamiltonian JainA05LocalKernel JainA06

variable {N M q p : ℕ} (e : Fin (N+1) ≃ Fin 6 ⊕ Fin (q+1))
  (c : ℂ) (y : Fin (q+1) → ℂ)

noncomputable def freeze : P N →ₐ[ℂ] P 5 :=
  aeval (fun i => Sum.elim (fun a => X a+C c) (fun b => C (y b)) (e i))

theorem freeze_in (a : Fin 6) : freeze e c y (X (e.symm (.inl a))) = X a+C c := by
  simp [freeze]

theorem freeze_out (b : Fin (q+1)) : freeze e c y (X (e.symm (.inr b))) = C (y b) := by
  simp [freeze]

theorem freeze_config (a : Config 5 M) (v : Config q M) :
    freeze e c y (configMonomial (mergeCfg e a v)) =
      eval y (configMonomial v) • push c (configMonomial a) := by
  rw [split_monomial e (Equiv.refl _),config_product,config_product,
    config_product,map_mul,Algebra.smul_def,algebraMap_eq]
  simp [JainA05RankStability.Exterior.outIdx,JainA05RankStability.Exterior.inIdx,
    outsideFirst,freeze,push]

theorem freeze_slice (f : FluxSpace N M) :
    freeze e c y f.val = ∑ v : Config q M,
      eval y (configMonomial v) • push c (slice e v f).val := by
  conv_lhs => rw [flux_reconstruct,← (configProductEquiv e).sum_comp,Fintype.sum_prod_type]
  rw [Finset.sum_comm,map_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [flux_reconstruct,map_sum,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change freeze e c y (coeffVector f (mergeCfg e a v) •
    configMonomial (mergeCfg e a v)) = _
  rw [map_smul,freeze_config,map_smul,slice_coeff,smul_comm]

theorem freeze_K {F : P N} (hf : F ∈ K N p) :
    freeze e c y F ∈ K 5 p := by
  let f : FluxSpace N F.totalDegree := ⟨F,degreeOf_le_totalDegree F⟩
  change freeze e c y f.val ∈ _
  rw [freeze_slice]
  exact Submodule.sum_mem _ (fun v _ => Submodule.smul_mem _ _
    (push_mem _ (fun _ h => raise_K h) c (slice_K e (f:=f) hf v)))

theorem freeze_test (hp : 0 < p) {f : FluxSpace N M} (hf : f.val ∈ K N p)
    (hq : ∀ S, QAt p S (physicalEquiv _ _ f) = 0) :
    test p (freeze e c y f.val) = 0 := by
  change JainA09Profile.ell p _ = 0
  rw [freeze_slice,map_sum]
  apply Finset.sum_eq_zero
  intro v _
  rw [map_smul]
  exact smul_eq_zero_of_right _ (tower_push (all_towers e hp hf hq v) c)

end FQHEResearch.SingleHole.Six

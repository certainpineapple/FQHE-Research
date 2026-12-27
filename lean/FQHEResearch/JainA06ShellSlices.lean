import FQHEResearch.JainA06Minimum
import FQHEResearch.JainA05RankStabilitySliceLemma
import FQHEResearch.JainA05LocalEquality

/-! §14, closed shells. The polynomial coefficient functionals of the
slice lemma are linear combinations of physical spectator extractions. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02OriginalEq13 JainA01OriginalHamiltonian JainA01HighestProjection
open JainA02PhysicalAdjoint JainA02FluxHilbert JainA05LocalKernel
open JainA05RankStability.Exterior

variable {n k u M : ℕ} {J : Type} [Fintype J]
  (e : Fin (n+1) ≃ Fin (k+1) ⊕ J) (b : J ≃ Fin (u+1))

def outsideFirst : Split n u k :=
  e.trans ((Equiv.sumCongr (Equiv.refl _) b).trans (Equiv.sumComm _ _))

theorem config_product (a : Config k M) :
    configMonomial a = ∏ i, (X i : P k) ^ (a i).val := by
  rw [configMonomial,monomial_eq,Finsupp.prod_fintype]
  · rw [map_one,one_mul]
    rfl
  · intro i; simp

omit [Fintype J] in
theorem split_monomial (a : Config k M) (v : J → Fin (M+1)) :
    configMonomial (mergeCfg e a v) =
      rename (outIdx (outsideFirst e b)) (configMonomial (v ∘ b.symm)) *
      rename (inIdx (outsideFirst e b)) (configMonomial a) := by
  rw [config_product,config_product,config_product,← (outsideFirst e b).symm.prod_comp,
    Fintype.prod_sum_type,map_prod,map_prod]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [map_pow,rename_X]
    simp [mergeCfg,outIdx,outsideFirst]
  · apply Finset.prod_congr rfl
    intro i _
    rw [map_pow,rename_X]
    simp [mergeCfg,inIdx,outsideFirst]

theorem coefficient_from_slices [DecidableEq J] (d : Exp u) (f : FluxSpace n M) :
    coefficient (outsideFirst e b) d f.val =
      ∑ v : J → Fin (M+1), coeff d (configMonomial (v ∘ b.symm)) •
        (JainA06.slice e v f).val := by
  conv_lhs => rw [flux_reconstruct,← (configProductEquiv e).sum_comp,Fintype.sum_prod_type]
  rw [Finset.sum_comm,map_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [flux_reconstruct,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change coefficient _ _ (coeffVector f (mergeCfg e a v) •
    configMonomial (mergeCfg e a v)) = _
  rw [map_smul,split_monomial e b,coefficient_pure,slice_coeff,smul_comm]

theorem some_frame (hl : k < n) :
    ∃ (S : Finset (Fin (n+1))) (_h : S.card = k+1) (u : ℕ),
      Nonempty ({i // i ∉ S} ≃ Fin (u+1)) := by
  obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq
    (s:= (Finset.univ : Finset (Fin (n+1)))) (n:=k+1) (by simp; omega)
  refine ⟨S,hs,n-k-1,⟨Fintype.equivOfCardEq ?_⟩⟩
  have ht := Fintype.card_congr (partitionS S)
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin,hs] at ht
  rw [Fintype.card_fin]
  omega

end FQHEResearch.JainA06

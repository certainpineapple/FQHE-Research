import FQHEResearch.JainA09Descendants

/-! Paper I, §28. Adjacent weight counts give multiplicities
without the magnetic degeneracy. -/

namespace FQHEResearch.JainA09Multiplicity
open FQHEResearch Module
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02FluxEigen
open JainA02LadderAlgebra JainA02FluxOperators JainA02FluxBasis JainA02UnitaryHighestSpan
open JainA01HighestProjection JainA09Profile JainA09Ladder JainA09Pole
open JainA09Invariant JainA09Descendants JainA09OrthogonalSum

variable {N M t : ℕ} {S : Finset (Fin (N+1))} {U : Submodule ℂ (H N M)}

noncomputable def weight (S : Finset (Fin (N+1))) (U : Submodule ℂ (H N M)) (t : ℕ) :=
  U ⊓ LinearMap.ker (transport (zFlux S) - weightAt M S t • LinearMap.id)

theorem weight_mem (f : FluxSpace N M) :
    physicalEquiv _ _ f ∈ weight S U t ↔
      physicalEquiv _ _ f ∈ U ∧ zFlux S f = weightAt M S t • f := by
  rw [weight,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.id_apply,sub_eq_zero,transport_apply,← map_smul,(physicalEquiv N M).injective.eq_iff]

theorem weight_dimension (hU : Invariant S U) (ht : 2*t ≤ S.card*M) :
    finrank ℂ (weight S U t) =
      ∑ m ∈ Finset.range (t+1), finrank ℂ (highest S U m) := by
  rw [← Fin.sum_univ_eq_sum_range]
  let T := fun i : Fin (t+1) => down S U i.val (t-i.val)
  refine count (V:=fun i : Fin (t+1) => highest S U i.val) T _ ?_ ?_ ?_ ?_
  · intro i
    exact down_injective (by omega)
  · intro i j hij x y
    unfold T
    rw [down_eq,down_eq]
    exact down_orthogonal x.prop.2 y.prop.2 _ _ (Or.inl fun h => hij (Fin.ext h))
  · intro i x
    unfold T
    rw [down_eq]
    have he : x.val ∈ peakSpace S i.val := x.prop.2
    have hu := descent_mem _ _ hU.lower _ x.prop.1 (t-i.val)
    obtain ⟨f,hf⟩ := (physicalEquiv N M).surjective x.val
    rw [← hf,transported_descent,weight_mem]
    rw [← hf,transported_descent] at hu
    rw [← hf,peak_flux] at he
    refine ⟨hu,?_⟩
    rw [descendant_flux_weight _ _ _ _ he.2,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
  · intro W hw
    have h : U ≤ W.comap (pole S t) := by
      apply invariant_induction hU
      intro f m _ hf hr hz r
      rw [Submodule.mem_comap,pole_weight _ (descendant_flux_weight S f m r hz)]
      split
      · rename_i he
        let i : Fin (t+1) := ⟨m,by omega⟩
        have hh := hw i ⟨_,hf,(peak_flux f _ _).mpr ⟨hr,hz⟩⟩
        unfold T at hh
        rw [down_eq,transported_descent,show t-i.val = r by change t-m=r; omega] at hh
        exact hh
      · exact W.zero_mem
    intro x hx
    obtain ⟨f,rfl⟩ := (physicalEquiv N M).surjective x
    obtain ⟨hu,hz⟩ := (weight_mem _).mp hx
    have hh := h hu
    rwa [Submodule.mem_comap,pole_weight _ hz,if_pos rfl] at hh

theorem adjacent (hU : Invariant S U) (ht : 2*(t+1) ≤ S.card*M) :
    finrank ℂ (weight S U (t+1)) = finrank ℂ (weight S U t) +
      finrank ℂ (highest S U (t+1)) := by
  rw [weight_dimension hU ht,weight_dimension hU (by omega),Finset.sum_range_succ]

end FQHEResearch.JainA09Multiplicity

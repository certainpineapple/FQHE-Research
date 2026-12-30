import FQHEResearch.JainA09Profile
import FQHEResearch.JainA09OrthogonalSum

/-! Paper I, §28. Weight and distance from the peak distinguish
orthogonal summands, even when different spins meet at one weight. -/

namespace FQHEResearch.JainA09Descendants
open FQHEResearch
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02FluxEigen
open JainA02LadderAlgebra JainA02FluxOperators JainA02FluxBasis
open JainA01HighestProjection JainA09Profile JainA09Ladder

variable {N M m n : ℕ} {S : Finset (Fin (N+1))} {U : Submodule ℂ (H N M)}

noncomputable def highest (S : Finset (Fin (N+1))) (U : Submodule ℂ (H N M))
    (m : ℕ) := U ⊓ peakSpace S m

noncomputable def down (S : Finset (Fin (N+1))) (U : Submodule ℂ (H N M))
    (m r : ℕ) : highest S U m →ₗ[ℂ] H N M :=
  (transport (lowerFlux S) ^ r).comp (highest S U m).subtype

theorem down_eq (r : ℕ) (x : highest S U m) :
    down S U m r x = descent (transport (lowerFlux S)) r x.val := by
  change (transport (lowerFlux S) ^ r) x.val = _
  induction r with
  | zero => rfl
  | succ r ih => rw [pow_succ',Module.End.mul_apply,ih,descent]

private theorem drop_zero (f : FluxSpace N M) (r : ℕ)
    (hx : physicalEquiv _ _ f ∈ peakSpace S m)
    (he : descent (transport (lowerFlux S)) r (physicalEquiv N M f) = 0)
    (hr : 2*m+r ≤ S.card*M) : physicalEquiv N M f = 0 := by
  rw [transported_descent,← (physicalEquiv N M).map_zero] at he
  obtain ⟨hR,hZ⟩ := (peak_flux f S m).mp hx
  have hf : f = 0 := Classical.byContradiction fun hn =>
    (ladder_nonzero hn hR hZ).mpr hr ((physicalEquiv N M).injective he)
  rw [hf,(physicalEquiv N M).map_zero]

theorem down_injective {r : ℕ} (hr : 2*m+r ≤ S.card*M) :
    Function.Injective (down S U m r) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  rw [down_eq] at hx
  have he : x.val ∈ peakSpace S m := x.prop.2
  apply Subtype.ext
  change x.val = 0
  obtain ⟨f,hf⟩ := (physicalEquiv N M).surjective x.val
  rw [← hf] at he hx ⊢
  exact drop_zero f r he hx hr

theorem down_orthogonal {x y : H N M} (hx : x ∈ peakSpace S m) (hy : y ∈ peakSpace S n)
    (r s : ℕ) (hd : m ≠ n ∨ r ≠ s) :
    @inner ℂ _ _ (descent (transport (lowerFlux S)) r x)
      (descent (transport (lowerFlux S)) s y) = 0 := by
  obtain ⟨hr,hz⟩ := (peak_mem _ _ _).mp hx
  obtain ⟨hr',hz'⟩ := (peak_mem _ _ _).mp hy
  induction r generalizing s with
  | zero =>
    cases s with
    | zero =>
      obtain ⟨f,rfl⟩ := (physicalEquiv N M).surjective y
      exact (Submodule.mem_orthogonal _ _).mp
        (descendant_peak_orthogonal S f n 0 m ((peak_flux _ _ _).mp hy).2 (by omega)) x hx
    | succ s => rw [descent,descent,transport_lower_adjoint,hr,inner_zero_left]
  | succ r ih =>
    cases s with
    | zero => rw [descent,descent,← transport_raise_adjoint,hr',inner_zero_right]
    | succ s =>
      have he := descend_raise _ _ _ (transport_lie _ _ _ (actual_flux_lie S)) y _ hr' hz' s
      rw [descent,← transport_raise_adjoint,he,inner_smul_right,ih s (by omega),mul_zero]

end FQHEResearch.JainA09Descendants

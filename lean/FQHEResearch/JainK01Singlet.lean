import FQHEResearch.JainK01Height
import FQHEResearch.JainK01Translation

/-! Paper II, Appendix A1. Both the filled shell and its Jastrow
input have total spin zero in the sphere metric. -/

open MvPolynomial
namespace FQHEResearch.JainK01Singlet
open FQHEResearch
open JainK01Tensor JainK01Projection JainK01Translation JainK01Height JainK01Grade
open JainA02PhysicalDelta JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02AlgebraicZeroUpper JainA02DegreeBudget

variable {N n M p : ℕ}

def Singlet (f : FluxSpace N M) : Prop :=
  raiseFlux Finset.univ f = 0 ∧ zFlux Finset.univ f = 0 ∧ lowerFlux Finset.univ f = 0

theorem singlet_of_raise_zero {f : FluxSpace N M}
    (hr : raiseFlux Finset.univ f = 0) (hz : zFlux Finset.univ f = 0) : Singlet f := by
  refine ⟨hr,hz,?_⟩
  have he := (actual_flux_lie Finset.univ).RL f
  rw [hr,hz,map_zero,sub_zero] at he
  apply (physicalEquiv N M).injective
  rw [map_zero]
  have hh := transport_raise_adjoint Finset.univ (physicalEquiv N M f)
    (physicalEquiv N M (lowerFlux Finset.univ f))
  rw [transport_apply,transport_apply,he,map_zero,inner_zero_right] at hh
  exact inner_self_eq_zero.mp hh.symm

theorem wave_singlet (s : Shell N n) (hn : 3 ≤ n) (hp : 1 ≤ p) :
    Singlet (wave s p) :=
  singlet_of_raise_zero (wave_raise s hn hp) (wave_z s hn p)

noncomputable def jastrow (N p : ℕ) : FluxSpace N (p*N) :=
  ⟨Delta N ^ p, fun i => by rw [degree_pow_exact _ _ (Delta_ne _) _,Delta_coordinate_degree]⟩

theorem jastrow_singlet (N p : ℕ) : Singlet (jastrow N p) := by
  apply singlet_of_raise_zero
  · exact Subtype.ext (raise_delta_pow N p)
  apply zero_weight
  intro x hx
  have h := delta_grade p (exponent x) (mem_support_iff.mpr hx)
  change ∑ i, x i = _ at h
  rw [h]
  have hp : 2*(N+1).choose 2 = (N+1)*N := by nlinarith [twice_pairs (N+1)]
  rw [mul_left_comm,hp]
  ring

end FQHEResearch.JainK01Singlet

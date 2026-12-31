import FQHEResearch.ChargedF04Rotation
import FQHEResearch.JainA05LocalAction

/-! P.1 for arbitrary spectator functionals. Tracing the internal
side first gives the transposed pairing, so no tensor completion or
choice of basis is needed to test polynomial identities. -/

open MvPolynomial
namespace FQHEResearch.ParticleSupport
open JainA05RankStability.Exterior JainA02RelativeIdeal JainA05LocalAction

variable {n u r : ℕ}

def flipSplit (e : Split n u r) : Split n r u := e.trans (Equiv.sumComm _ _)

noncomputable def contract (e : Split n u r) (l : P u →ₗ[ℂ] ℂ) : P n →ₗ[ℂ] P r :=
  (Finsupp.lsum ℂ (fun d : Exp u => l (monomial d 1) • LinearMap.id (M:=P r))).comp
    (nestedEquiv e).toLinearMap

theorem contract_single (e : Split n u r) (l : P u →ₗ[ℂ] ℂ) (a : Exp u) (g : P r) :
    contract e l (rename (outIdx e) (monomial a 1) * rename (inIdx e) g) =
      l (monomial a 1) • g := by
  let F : P n := rename (outIdx e) (monomial a 1) * rename (inIdx e) g
  have he : nestedEquiv e F = monomial a g := by
    apply MvPolynomial.ext
    intro b
    change coeff b (separate e F) = _
    change coefficient e b F = _
    unfold F
    rw [coefficient_pure,coeff_monomial,coeff_monomial]
    split <;> simp
  let v : Exp u → P r →ₗ[ℂ] P r := fun d : Exp u => l (monomial d 1) • LinearMap.id (M:=P r)
  change Finsupp.lsum ℂ v (nestedEquiv e F) = _
  rw [he]
  exact Finsupp.lsum_single ℂ v a g

theorem contract_pure (e : Split n u r) (l : P u →ₗ[ℂ] ℂ) (f : P u) (g : P r) :
    contract e l (rename (outIdx e) f * rename (inIdx e) g) = l f • g := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add,add_mul,map_add,hf,hg,map_add,add_smul]
  | monomial a c =>
    have he : monomial a c = c • (monomial a 1 : P u) := by
      rw [← map_smul,smul_eq_mul,mul_one]
    rw [he,map_smul,smul_mul_assoc,map_smul,contract_single,map_smul,smul_eq_mul,mul_smul]

theorem pair_contract (e : Split n u r) (l : P u →ₗ[ℂ] ℂ) (m : P r →ₗ[ℂ] ℂ) (F : P n) :
    m (contract e l F) = l (contract (flipSplit e) m F) := by
  induction F using pure_induction e with
  | hadd F G hF hG => rw [map_add,map_add,map_add,map_add,hF,hG]
  | hmul f g =>
    rw [contract_pure,mul_comm]
    change m _ = l (contract (flipSplit e) m
      (rename (outIdx (flipSplit e)) g * rename (inIdx (flipSplit e)) f))
    rw [contract_pure,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

theorem contract_mem (e : Split n u r) (l : P u →ₗ[ℂ] ℂ)
    {S : Submodule ℂ (P n)} {F : P n} (hF : F ∈ S) : contract e l F ∈ support e S := by
  rw [reconstruct e F,map_sum]
  refine Submodule.sum_mem _ fun d _ => ?_
  rw [contract_single]
  exact Submodule.smul_mem _ _ (slice_mem e hF d)

theorem contract_coeff (e : Split n u r) (a : Exp u) (F : P n) :
    contract e (lcoeff ℂ a) F = coefficient e a F := by
  induction F using pure_induction e with
  | hadd F G hF hG => rw [map_add,map_add,hF,hG]
  | hmul f g => rw [contract_pure,coefficient_pure]; rfl

end FQHEResearch.ParticleSupport

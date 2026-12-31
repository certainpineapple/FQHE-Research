import FQHEResearch.ChargedF04Contraction

/-! Evaluation on the traced variables gives exactly the same subspace
as extraction of their monomial coefficients. The same holds off the
zero locus of a prescribed nonzero polynomial. -/

open MvPolynomial
namespace FQHEResearch.ParticleSupport
open JainA05RankStability.Exterior JainA02RelativeIdeal

variable {n u r : ℕ}

noncomputable def specialize (e : Split n u r) (z : Fin (u+1) → ℂ) : P n →ₐ[ℂ] P r :=
  aeval (Sum.elim (C ∘ z) X ∘ e)

theorem specialize_out (e : Split n u r) (z : Fin (u+1) → ℂ) (i : Fin (u+1)) :
    specialize e z (X (outIdx e i)) = C (z i) := by
  simp [specialize,outIdx]

theorem specialize_in (e : Split n u r) (z : Fin (u+1) → ℂ) (i : Fin (r+1)) :
    specialize e z (X (inIdx e i)) = X i := by
  simp [specialize,inIdx]

theorem specialize_pure (e : Split n u r) (z : Fin (u+1) → ℂ) (f : P u) (g : P r) :
    specialize e z (rename (outIdx e) f * rename (inIdx e) g) = eval z f • g := by
  have ho : specialize e z (rename (outIdx e) f) = C (eval z f) := by
    induction f using MvPolynomial.induction_on with
    | C c => simp [specialize]
    | add f g hf hg => simp only [map_add,hf,hg]
    | mul_X f i hf => simp only [map_mul,hf,rename_X,specialize_out,eval_X]
  have hi : specialize e z (rename (inIdx e) g) = g := by
    induction g using MvPolynomial.induction_on with
    | C c => simp [specialize]
    | add f g hf hg => simp only [map_add,hf,hg]
    | mul_X f i hf => simp only [map_mul,hf,rename_X,specialize_in]
  rw [map_mul,ho,hi,smul_eq_C_mul]

theorem eval_contract (e : Split n u r) (z : Fin (u+1) → ℂ) (m : P r →ₗ[ℂ] ℂ) (F : P n) :
    eval z (contract (flipSplit e) m F) = m (specialize e z F) := by
  induction F using pure_induction e with
  | hadd F G hF hG => simp only [map_add,hF,hG]
  | hmul f g =>
    rw [specialize_pure,map_smul,mul_comm]
    change eval z (contract (flipSplit e) m
      (rename (outIdx (flipSplit e)) g * rename (inIdx (flipSplit e)) f)) = _
    rw [contract_pure,smul_eq_C_mul,map_mul,eval_C,smul_eq_mul,mul_comm]

theorem interpolate_off (e : Split n u r) (F : P n) {D : P u} (hd : D ≠ 0)
    {V : Submodule ℂ (P r)} (h : ∀ z, eval z D ≠ 0 → specialize e z F ∈ V)
    (a : Exp u) : coefficient e a F ∈ V := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).mp
  intro m hm
  have he : D * contract (flipSplit e) m F = 0 := by
    apply chargedMv_eval_zero
    intro z
    rw [map_mul,eval_contract]
    by_cases hz : eval z D = 0
    · rw [hz,zero_mul]
    · rw [(V.mem_dualAnnihilator m).mp hm _ (h z hz),mul_zero]
  rw [← contract_coeff,pair_contract,(mul_eq_zero.mp he).resolve_left hd,map_zero]

theorem interpolate (e : Split n u r) (F : P n) {V : Submodule ℂ (P r)}
    (h : ∀ z, specialize e z F ∈ V) (a : Exp u) : coefficient e a F ∈ V :=
  interpolate_off e F one_ne_zero (fun z _ => h z) a

end FQHEResearch.ParticleSupport

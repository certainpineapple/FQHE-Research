import FQHEResearch.PairedH03Jet

/-! The homogeneous disk kernel on the symmetric quotient in (V.1)–(V.5). -/
noncomputable section
namespace FQHEResearch.PairedH03
open MvPolynomial Finset JainA02RelativeIdeal JainA05LocalKernel JainA02PhysicalDelta

variable {N : ℕ}

def sixth (p : P N) :=
  ∀ (S : Finset (Fin (N+1))) o, S.card = 6 → o ∈ S → p ∈ relativeIdeal o S 18

def disk (N D : ℕ) (t : ℂ) : Submodule ℂ (P N) where
  carrier := {p | IsHomogeneous p D ∧ Residual p ∧ sixth p ∧ Contact t p}
  zero_mem' := by
    refine ⟨(homogeneousSubmodule _ _ _).zero_mem,⟨?_,?_,?_,?_⟩,?_,contact_zero _⟩
    · intro σ; rw [map_zero]
    all_goals exact fun _ _ _ _ => Ideal.zero_mem _
  add_mem' := by
    rintro p q ⟨hp,hp',hp'',cp⟩ ⟨hq,hq',hq'',cq⟩
    refine ⟨hp.add hq,⟨?_,?_,?_,?_⟩,?_,cp.add cq⟩
    · intro σ; rw [map_add,hp'.sym,hq'.sym]
    · exact fun S o h ho => Ideal.add_mem _ (hp'.cluster3 S o h ho) (hq'.cluster3 S o h ho)
    · exact fun S o h ho => Ideal.add_mem _ (hp'.cluster4 S o h ho) (hq'.cluster4 S o h ho)
    · exact fun S o h ho => Ideal.add_mem _ (hp'.cluster5 S o h ho) (hq'.cluster5 S o h ho)
    · exact fun S o h ho => Ideal.add_mem _ (hp'' S o h ho) (hq'' S o h ho)
  smul_mem' := by
    rintro c p ⟨hp,hp',hp'',cp⟩
    refine ⟨(homogeneousSubmodule _ _ _).smul_mem _ hp,⟨?_,?_,?_,?_⟩,?_,cp.smul c⟩
    · intro σ; rw [map_smul,hp'.sym]
    all_goals rw [smul_eq_C_mul]
    · exact fun S o h ho => Ideal.mul_mem_left _ _ (hp'.cluster3 S o h ho)
    · exact fun S o h ho => Ideal.mul_mem_left _ _ (hp'.cluster4 S o h ho)
    · exact fun S o h ho => Ideal.mul_mem_left _ _ (hp'.cluster5 S o h ho)
    · exact fun S o h ho => Ideal.mul_mem_left _ _ (hp'' S o h ho)

def leftMul {I : Type} (p : MvPolynomial I ℂ) : MvPolynomial I ℂ →ₗ[ℂ] MvPolynomial I ℂ where
  toFun q := p*q
  map_add' := mul_add p
  map_smul' := fun _ _ => mul_smul_comm _ _ _

theorem leftMul_apply {I : Type} (p q : MvPolynomial I ℂ) : leftMul p q = p*q := rfl

theorem leftMul_inj {I : Type} [NoZeroDivisors (MvPolynomial I ℂ)] {p : MvPolynomial I ℂ}
    (hp : p ≠ 0) : Function.Injective (leftMul p) := by
  intro x y h
  rw [leftMul_apply,leftMul_apply] at h
  exact mul_left_cancel₀ hp h

def electron (N p D : ℕ) (t : ℂ) :=
  (disk N D t).map (leftMul (Delta N^(p-1)))

theorem electron_mem {p D : ℕ} {t : ℂ} {ψ : P N} : ψ ∈ electron N p D t ↔
    ∃ Q ∈ disk N D t, ψ = Delta N^(p-1) * Q := by
  simp only [electron,Submodule.mem_map,leftMul_apply,eq_comm]

theorem electron_dim (N p D : ℕ) (t : ℂ) :
    Module.finrank ℂ (electron N p D t) = Module.finrank ℂ (disk N D t) := by
  letI : NoZeroDivisors (P N) := finiteMvPolynomial_noZeroDivisors ℂ _
  have hi : Function.Injective (leftMul (Delta N^(p-1))) :=
    leftMul_inj (pow_ne_zero _ (Delta_ne N))
  unfold electron
  exact (Submodule.equivMapOfInjective _ hi (disk N D t)).finrank_eq.symm

end FQHEResearch.PairedH03

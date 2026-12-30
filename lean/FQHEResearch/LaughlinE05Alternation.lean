import FQHEResearch.LaughlinE05Divisibility

namespace FQHEResearch.LaughlinE05
open MvPolynomial Equiv Finset
open FQHEResearch.LaughlinE04 (P delta delta_rename delta_ne)
noncomputable section

variable {a m r : ℕ}

def sgn (σ : Perm (Fin a)) : ℝ := (Perm.sign σ : ℤ)

theorem sgn_sq (σ : Perm (Fin a)) : sgn σ * sgn σ = 1 := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [sgn,h]

theorem sgn_mul (σ τ : Perm (Fin a)) : sgn (σ*τ) = sgn σ * sgn τ := by
  simp [sgn]

theorem delta_alternates (hm : m+1=2*r) (p : Sym a) :
    Alternates (delta a ^ m * p.val) := by
  intro σ
  have h : sgn σ ^ m = sgn σ := by
    rw [show m=2*(r-1)+1 by omega,pow_succ,pow_mul,sq,sgn_sq,one_pow,one_mul]
  rw [map_mul,p.property σ,map_pow,delta_rename,mul_pow,← map_pow,
    mul_assoc,smul_eq_C_mul]
  change C (sgn σ ^ m) * _ = C (sgn σ) * _
  rw [h]

theorem alt_factor {q : P a} (h : Alternates q) :
    ∃ p : Sym a, q = delta a * p.val := by
  obtain ⟨p,rfl⟩ := alt_divides h
  refine ⟨⟨p,?_⟩,rfl⟩
  intro σ
  have he := h σ
  rw [map_mul,delta_rename,smul_eq_C_mul,← mul_assoc] at he
  have hn : sgn σ ≠ 0 := left_ne_zero_of_mul (by rw [sgn_sq]; exact one_ne_zero)
  exact mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr hn) (delta_ne a)) he

def alternator (q : P a) := ∑ σ : Perm (Fin a), sgn σ • rename σ q

theorem alternator_alt (q : P a) : Alternates (alternator q) := by
  intro τ
  change rename τ _ = sgn τ • _
  rw [alternator,map_sum,smul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
  apply sum_congr rfl
  intro σ _
  change rename τ _ = sgn τ • sgn (τ*σ) • rename (τ*σ) q
  rw [map_smul,rename_rename,smul_smul,sgn_mul,← mul_assoc,sgn_sq,one_mul]
  rfl

/-- An alternating functional on polynomials is determined by
the tests ΔP, with P symmetric. -/
theorem alt_detect (F : P a →ₗ[ℝ] ℝ)
    (hf : ∀ σ : Perm (Fin a), ∀ q, F (rename σ q) = sgn σ * F q)
    (hz : ∀ p : Sym a, F (delta a * p.val) = 0) (q : P a) : F q = 0 := by
  obtain ⟨p,hp⟩ := alt_factor (alternator_alt q)
  have ht : F (alternator q) = 0 := by rw [hp,hz]
  have h (σ : Perm (Fin a)) : F (sgn σ • rename σ q) = F q := by
    rw [map_smul,hf,smul_eq_mul,← mul_assoc,sgn_sq,one_mul]
  rw [alternator,map_sum] at ht
  simp only [h,sum_const,card_univ,nsmul_eq_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end
end FQHEResearch.LaughlinE05

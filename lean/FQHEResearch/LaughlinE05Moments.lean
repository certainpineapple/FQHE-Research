import FQHEResearch.LaughlinE05TripleCoeff

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset
noncomputable section

def exTwo (u v : ℕ) : Expo 2 := Finsupp.single 0 u + Finsupp.single 1 v

@[simp] theorem exTwo_zero (u v : ℕ) : exTwo u v 0 = u := by simp [exTwo]
@[simp] theorem exTwo_one (u v : ℕ) : exTwo u v 1 = v := by simp [exTwo]

theorem exTwo_add (u v x y : ℕ) :
    exTwo u v + exTwo x y = exTwo (u+x) (v+y) := by
  ext i
  fin_cases i <;> simp

theorem exTwo_eq (u v x y : ℕ) : exTwo u v = exTwo x y ↔ u = x ∧ v = y := by
  constructor
  · intro h
    exact ⟨by simpa using DFunLike.congr_fun h 0,by simpa using DFunLike.congr_fun h 1⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- The degree-K antisymmetric power moment on labelled polynomial coefficients. -/
def momentTwo (K s : ℕ) : P 2 →ₗ[ℝ] ℝ :=
  ∑ j ∈ range (K+1), (((2:ℝ)*j-K)^s) • lcoeff ℝ (exTwo (K-j) j)

theorem moment_monic (K s u v : ℕ) :
    momentTwo K s (monomial (exTwo u v) 1) =
      if u+v = K then ((v:ℝ)-u)^s else 0 := by
  classical
  simp only [momentTwo,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    lcoeff_apply,coeff_monomial]
  by_cases h : u+v = K
  · rw [if_pos h, sum_eq_single v]
    · rw [if_pos (by rw [show K-v=u by omega])]
      push_cast
      have : (K:ℝ) = u+v := by exact_mod_cast h.symm
      rw [this]
      ring
    · intro b _ hb
      rw [if_neg (by intro he; have := (exTwo_eq _ _ _ _).mp he; omega),mul_zero]
    · simp [show v < K+1 by omega]
  · rw [if_neg h]
    apply sum_eq_zero
    intro j hj
    rw [if_neg,mul_zero]
    intro he
    have := (exTwo_eq _ _ _ _).mp he
    have := mem_range.mp hj
    omega

end
end FQHEResearch.LaughlinE05

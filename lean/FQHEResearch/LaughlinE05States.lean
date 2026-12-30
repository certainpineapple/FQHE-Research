import FQHEResearch.LaughlinE05Alternation

namespace FQHEResearch.LaughlinE05
open MvPolynomial Equiv Finset
open FQHEResearch.LaughlinE04 (P Expo Fits box erased delta)
noncomputable section

variable {a L : ℕ}

/-- Polynomial tests are in reversed orbital order. The value on a monomial
with exponents L-i is the coefficient of the labelled orbital tuple i. -/
def states (a L : ℕ) : Submodule ℝ (P a →ₗ[ℝ] ℝ) where
  carrier := {F | (∀ σ : Perm (Fin a), ∀ p, F (rename σ p) = sgn σ * F p) ∧
    ∀ p ∈ erased a L, F p = 0}
  zero_mem' := by constructor <;> simp
  add_mem' := by
    intro F G hF hG
    constructor
    · intro σ p
      rw [LinearMap.add_apply,LinearMap.add_apply,hF.1,hG.1,mul_add]
    · intro p hp
      rw [LinearMap.add_apply,hF.2 _ hp,hG.2 _ hp,add_zero]
  smul_mem' := by
    intro c F hF
    constructor
    · intro σ p
      rw [LinearMap.smul_apply,LinearMap.smul_apply,hF.1,smul_eq_mul,
        smul_eq_mul,mul_left_comm]
    · intro p hp
      rw [LinearMap.smul_apply,hF.2 _ hp,smul_zero]

abbrev State (a L : ℕ) := ↥(states a L)

def test (p : P a) : Module.Dual ℝ (State a L) where
  toFun x := x.val p
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem test_apply (p : P a) (x : State a L) : test p x = x.val p := rfl

def theta (a L : ℕ) : Sym a →ₗ[ℝ] Module.Dual ℝ (State a L) where
  toFun p := test (delta a * p.val)
  map_add' := by
    intro p q
    ext x
    simp [test_apply,mul_add]
  map_smul' := by
    intro c p
    ext x
    simp [test_apply,mul_smul_comm]

theorem theta_apply (p : Sym a) (x : State a L) :
    theta a L p x = x.val (delta a * p.val) := rfl

theorem state_ext {x : State a L} (h : ∀ e : Expo a, Fits L e → x.val (monomial e 1) = 0) :
    x = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro p
  rw [as_sum p,map_sum]
  change _ = 0
  apply sum_eq_zero
  intro e _
  by_cases he : Fits L e
  · rw [show monomial e (coeff e p) = (coeff e p) • (monomial e 1 : P a) by
      rw [smul_monomial,smul_eq_mul,mul_one],map_smul,h e he,smul_zero]
  · apply x.property.2
    intro d hd
    rw [coeff_monomial, if_neg]
    rintro rfl
    exact he hd

instance finite_states (a L : ℕ) : FiniteDimensional ℝ (State a L) := by
  let t (i : Fin a → Fin (L+1)) : Expo a :=
    Finsupp.equivFunOnFinite.symm (fun j => (i j).val)
  let f : State a L →ₗ[ℝ] ((Fin a → Fin (L+1)) → ℝ) :=
    LinearMap.pi (fun i => test (monomial (t i) 1))
  refine FiniteDimensional.of_injective f ?_
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply state_ext
  intro e he
  let i : Fin a → Fin (L+1) := fun j => ⟨e j,Nat.lt_succ_of_le (he j)⟩
  have hi : t i = e := by ext; rfl
  rw [← hi]
  exact congrFun hx i

theorem theta_injective_test {x : State a L} (h : ∀ p, theta a L p x = 0) : x = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro q
  exact alt_detect x.val x.property.1 h q

end
end FQHEResearch.LaughlinE05

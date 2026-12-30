import FQHEResearch.LaughlinE05Duality
import FQHEResearch.LaughlinE05Transfer
import FQHEResearch.LaughlinE05Multipliers

namespace FQHEResearch.LaughlinE05
open MvPolynomial
open FQHEResearch.LaughlinE04 (P delta)
noncomputable section

variable {a L m r : ℕ}

/-- All products of an ideal generator suffice to test a linear map. -/
theorem ideal_test {R : Type} [CommRing R] [Algebra ℝ R]
    (F : R →ₗ[ℝ] ℝ) (s : Set R) :
    (∀ y ∈ Ideal.span s, F y = 0) ↔ ∀ y ∈ s, ∀ p, F (y*p) = 0 := by
  refine ⟨fun h y hy p => h _ (Ideal.mul_mem_right _ _ (Ideal.subset_span hy)),?_⟩
  intro h y hy
  let I : Ideal R :=
    { carrier := {x | ∀ p, F (x*p)=0}
      zero_mem' := by intro p; simp
      add_mem' := by intro x z hx hz p; rw [add_mul,map_add,hx,hz,add_zero]
      smul_mem' := by intro c x hx p; rw [smul_eq_mul,mul_comm c x,mul_assoc]; exact hx _ }
  have hi : Ideal.span s ≤ I := Ideal.span_le.mpr (fun x hx => h x hx)
  simpa only [mul_one] using hi hy 1

def observed (x : State a L) : Sym a →ₗ[ℝ] ℝ where
  toFun p := theta a L p x
  map_add' _ _ := by rw [map_add,LinearMap.add_apply]
  map_smul' _ _ := by rw [map_smul,LinearMap.smul_apply]; rfl

theorem step_tests (x : State (a+1) L) (r k : ℕ) :
    (∀ t, ∀ u : Sym a, theta a L (symG a r k * u) (contract a L t x) = 0) ↔
    (∀ t, ∀ v : Sym (a+1), theta (a+1) L (transfer a r k t * v) x = 0) := by
  let base := rename Fin.succ (delta a * (symG a r k).val)
  let F := x.val.comp (LinearMap.mul ℝ _ base)
  have h1 (t : ℕ) (u : Sym a) :
      theta a L (symG a r k * u) (contract a L t x) =
        F (X 0 ^ t * rename Fin.succ u.val) := by
    rw [theta_apply,contract_apply,Subalgebra.coe_mul,← mul_assoc,map_mul (rename (R := ℝ) (@Fin.succ a))]
    exact congrArg x.val (mul_left_comm _ _ _)
  have h2 (t : ℕ) (v : Sym (a+1)) :
      theta (a+1) L (transfer a r k t * v) x = 0 ↔ F (X 0 ^ t * v.val) = 0 := by
    rw [transfer_test,mul_eq_zero,or_iff_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)),
      mul_eq_zero,or_iff_right (by simp),mul_comm (X 0 ^ t),mul_assoc]
    rfl
  simp only [h1,h2]
  exact same_multipliers F

theorem contract_tests (ha : 0 < a) (hm : m+1=2*r) (x : State (a+1) L) :
    (∀ t, contract a L t x ∈ windowSupport a m L hm) ↔
    ∀ y ∈ propagated (symG (a+1) 1) (symG (a+1) r) r (a+1) (firstIndex r (L+1) a),
      theta (a+1) L y x = 0 := by
  change _ ↔ ∀ y ∈ Ideal.span _, observed x y = 0
  rw [ideal_test]
  constructor
  · rintro h _ ⟨k,t,hk,rfl⟩ v
    apply (step_tests x r k).mp _ t v
    intro i u
    apply (mem_windowSupport ha hm _).mp (h i)
    exact Ideal.mul_mem_right _ _ (mem_tail _ hk)
  · intro h t
    apply (mem_windowSupport ha hm _).mpr
    change ∀ y ∈ relations a r (L+1), observed (contract a L t x) y = 0
    rw [relations,tail,ideal_test]
    rintro _ ⟨k,hk,rfl⟩ u
    apply (step_tests x r k).mpr _ t u
    intro i v
    exact h _ ⟨k,i,hk,rfl⟩ v

end
end FQHEResearch.LaughlinE05

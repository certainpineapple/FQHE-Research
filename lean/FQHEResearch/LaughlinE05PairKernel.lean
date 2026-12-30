import FQHEResearch.LaughlinE05PairComplete

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset Equiv
noncomputable section

theorem symmetric_tests (F : P 2 →ₗ[ℝ] ℝ)
    (h : ∀ u v, F (symMono u v) = 0) (p : Sym 2) : F p.val = 0 := by
  classical
  let σ : Perm (Fin 2) := swap 0 1
  have hz (d : Expo 2) : F (monomial d 1 + rename σ (monomial d 1)) = 0 := by
    rw [rename_monomial,exTwo_eta d |>.symm]
    change F (_ + monomial ((exTwo (d 0) (d 1)).mapDomain (swap 0 1)) 1) = 0
    rw [exTwo_swap]
    exact h _ _
  have hh : F (p.val + rename σ p.val) = 0 := by
    conv_lhs => arg 2; rw [as_sum p.val]
    rw [map_sum,← sum_add_distrib,map_sum]
    apply sum_eq_zero
    intro d _
    rw [show monomial d (coeff d p.val) = (coeff d p.val) • monomial d 1 by
      rw [smul_monomial,smul_eq_mul,mul_one],map_smul,← smul_add,map_smul,hz,smul_zero]
  rw [p.property σ,map_add] at hh
  linarith

theorem pairPass_iff (hL : 2 ≤ L) (x : State 2 L) :
    x ∈ windowSupport 2 5 L (show 5+1=2*3 by decide) ↔ pairPass x := by
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨fun K hK s hs => pairOp_kills L K s hK hs q,boundary_kills L q⟩
  · intro hx
    apply (mem_windowSupport (by omega) (show 5+1=2*3 by decide) x).mpr
    change ∀ p ∈ relations 2 3 (L+1), observed x p = 0
    rw [relations,tail,ideal_test]
    rintro _ ⟨k,hk,rfl⟩ p
    have hk' : L ≤ k+2 := by unfold firstIndex at hk; omega
    let F : P 2 →ₗ[ℝ] ℝ := x.val.comp
      (LinearMap.mul ℝ _ (delta 2 * g 2 3 k))
    have hf : ∀ u v, F (symMono u v) = 0 := by
      intro u v
      change x.val ((delta 2 * g 2 3 k) * symMono u v) = 0
      rw [mul_comm]
      exact eval_sym_zero x hL hx u v k hk'
    have ht := symmetric_tests F hf p
    change x.val ((delta 2 * g 2 3 k) * p.val) = 0 at ht
    change x.val (delta 2 * ((symG 2 3 k).val * p.val)) = 0
    rw [← mul_assoc]
    change x.val (delta 2 * incl 2 (symG 2 3 k) * p.val) = 0
    rw [incl_symG]
    exact ht

end
end FQHEResearch.LaughlinE05

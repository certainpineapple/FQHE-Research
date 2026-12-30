import FQHEResearch.LaughlinE05MomentZero

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset Equiv
noncomputable section

theorem exTwo_swap (u v : ℕ) :
    (exTwo u v).mapDomain (swap 0 1) = exTwo v u := by
  ext i
  rw [Finsupp.mapDomain_equiv_apply]
  fin_cases i <;> simp

theorem alt_two_coeff {p : P 2} (hp : Alternates p) (u v : ℕ) :
    coeff (exTwo v u) p = - coeff (exTwo u v) p := by
  have h := coeff_rename_mapDomain (swap (0 : Fin 2) 1) (swap _ _).injective p (exTwo u v)
  rw [exTwo_swap,hp,coeff_smul] at h
  have hs : sgn (swap (0 : Fin 2) 1) = -1 := by
    simp [sgn,Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  change sgn (swap (0 : Fin 2) 1) * coeff (exTwo v u) p = _ at h
  rw [hs,neg_one_mul] at h
  linarith

def halfTwo (K : ℕ) (w : ℕ → ℝ) (p : P 2) : ℝ :=
  ∑ j ∈ range (K+1), if K-j < j then w j * coeff (exTwo (K-j) j) p else 0

theorem reflect_sum (K : ℕ) (f : ℕ → ℝ)
    (hf : ∀ j ≤ K, f (K-j) = f j) (hz : ∀ j ≤ K, K-j = j → f j = 0) :
    (∑ j ∈ range (K+1), f j) = 2 * ∑ j ∈ range (K+1), if K-j < j then f j else 0 := by
  have h : (∑ j ∈ range (K+1), if j < K-j then f j else 0) =
      ∑ j ∈ range (K+1), if K-j < j then f j else 0 := by
    rw [← sum_range_reflect (fun j => if K-j < j then f j else 0) (K+1)]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ K := by have := mem_range.mp hj; omega
    simp only [Nat.add_sub_cancel,show K-(K-j)=j by omega,hf j hj']
  rw [two_mul]
  conv_lhs =>
    arg 2
    ext j
    skip
  nth_rw 1 [← h]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ K := by have := mem_range.mp hj; omega
  by_cases h1 : j < K-j
  · simp [h1,show ¬ K-j < j by omega]
  by_cases h2 : K-j < j
  · simp [h1,h2]
  simp [h1,h2,hz j hj' (by omega)]

theorem moment_half (K s : ℕ) (hs : s = 1 ∨ s = 3) {p : P 2} (hp : Alternates p) :
    momentTwo K s p = 2 * halfTwo K (fun j => ((2:ℝ)*j-K)^s) p := by
  classical
  simp only [momentTwo,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,lcoeff_apply,halfTwo]
  apply reflect_sum
  · intro j hj
    rw [show K-(K-j)=j by omega,alt_two_coeff hp (K-j) j]
    have hc : ((K-j:ℕ):ℝ) = K-j := Nat.cast_sub hj
    rw [hc]
    rcases hs with rfl | rfl <;> ring
  · intro j hj he
    have hc : (2:ℝ)*j-K = 0 := by
      have : 2*j=K := by omega
      exact_mod_cast (show (2:ℤ)*j-K=0 by omega)
    rcases hs with rfl | rfl <;> simp [hc]

end
end FQHEResearch.LaughlinE05

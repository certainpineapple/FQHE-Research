import FQHEResearch.LaughlinE05StateMoments

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset
noncomputable section

theorem pairOp_eval (x : State 2 L) (K : ℕ) (w : ℕ → ℝ) :
    pairOp L K w x = ∑ j ∈ physIndex L K,
      w j * x.val (orbitalTest L (exTwo (K-j) j)) := by
  classical
  unfold pairOp physIndex
  rw [sum_filter,LinearMap.sum_apply]
  apply sum_congr rfl
  intro j _
  by_cases h : K-j < j ∧ j ≤ L <;> simp [h,test_apply,smul_eq_mul]

theorem moment_bridge (x : State 2 L) (n s : ℕ) (hn : n ≤ 2*L)
    (hl : L ≤ n+1) (hs : s=1 ∨ s=3) :
    stateMoment x n s = -(2:ℝ) * pairOp L (2*L-n) (weightTwo (2*L-n) s) x := by
  classical
  rw [stateMoment_raw x n s hs,pairOp_eval]
  have hb : (∑ j ∈ rawIndex L n, ((2:ℝ)*j-n)^s *
      x.val (monomial (exTwo (n-j) j) 1)) =
      -(∑ t ∈ physIndex L (2*L-n), weightTwo (2*L-n) s t *
        x.val (orbitalTest L (exTwo (2*L-n-t) t))) := by
    rw [← sum_neg_distrib]
    refine sum_bij (fun j _ => L-(n-j)) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [rawIndex,mem_filter,mem_range] at hj
      simp only [physIndex,mem_filter,mem_range]
      omega
    · intro i hi j hj he
      simp only [rawIndex,mem_filter,mem_range] at hi hj
      change L-(n-i) = L-(n-j) at he
      omega
    · intro t ht
      simp only [physIndex,mem_filter,mem_range] at ht
      refine ⟨L-(2*L-n-t),?_,?_⟩
      · simp only [rawIndex,mem_filter,mem_range]
        omega
      · change L-(n-(L-(2*L-n-t))) = t
        omega
    · intro j hj
      simp only [rawIndex,mem_filter,mem_range] at hj
      have he : orbitalTest L (exTwo (2*L-n-(L-(n-j))) (L-(n-j))) =
          monomial (exTwo j (n-j)) 1 := by
        unfold orbitalTest
        apply congrArg (fun d : Expo 2 => monomial d (1:ℝ))
        ext i
        fin_cases i <;> simp [box,exTwo] <;> omega
      have hc : ((2:ℝ) * (L-(n-j):ℕ) - (2*L-n:ℕ)) = (2:ℝ)*j-n := by
        have h1 : (L-(n-j)) + (n-j) = L := by omega
        have h2 : (2*L-n)+n=2*L := by omega
        have h3 : (n-j)+j=n := by omega
        have h1' : ((L-(n-j):ℕ):ℝ) + (n-j:ℕ) = L := by exact_mod_cast h1
        have h2' : ((2*L-n:ℕ):ℝ) + n = 2*L := by exact_mod_cast h2
        have h3' : ((n-j:ℕ):ℝ) + j = n := by exact_mod_cast h3
        linarith
      rw [he,state_swap x j (n-j)]
      unfold weightTwo
      rw [hc]
      ring
  rw [hb]
  ring

end
end FQHEResearch.LaughlinE05

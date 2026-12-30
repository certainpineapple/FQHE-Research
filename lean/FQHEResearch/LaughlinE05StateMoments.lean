import FQHEResearch.LaughlinE05HomTwo

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset Equiv
noncomputable section

theorem state_swap (x : State 2 L) (u v : ℕ) :
    x.val (monomial (exTwo v u) 1) = -x.val (monomial (exTwo u v) 1) := by
  have h := x.property.1 (swap (0 : Fin 2) 1) (monomial (exTwo u v) 1)
  rw [rename_monomial,exTwo_swap] at h
  have hs : sgn (swap (0 : Fin 2) 1) = -1 := by
    simp [sgn,Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  rw [hs,neg_one_mul] at h
  exact h

theorem state_out (x : State 2 L) (u v : ℕ) (h : L < u ∨ L < v) :
    x.val (monomial (exTwo u v) 1) = 0 := by
  apply x.property.2
  intro d hd
  rw [coeff_monomial,if_neg]
  intro he
  subst d
  rcases h with h | h
  · have := hd 0
    rw [exTwo_zero] at this
    omega
  · have := hd 1
    rw [exTwo_one] at this
    omega

def stateMoment (x : State 2 L) (n s : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), ((2:ℝ)*j-n)^s * x.val (monomial (exTwo (n-j) j) 1)

theorem stateMoment_half (x : State 2 L) (n s : ℕ) (hs : s=1 ∨ s=3) :
    stateMoment x n s = 2 * ∑ j ∈ range (n+1),
      if n-j < j then ((2:ℝ)*j-n)^s * x.val (monomial (exTwo (n-j) j) 1) else 0 := by
  unfold stateMoment
  apply reflect_sum
  · intro j hj
    rw [show n-(n-j)=j by omega,state_swap]
    have hc : ((n-j:ℕ):ℝ) = n-j := Nat.cast_sub hj
    rw [hc]
    rcases hs with rfl | rfl <;> ring
  · intro j hj he
    have hc : (2:ℝ)*j-n = 0 := by
      have : (2:ℤ)*j-n=0 := by omega
      exact_mod_cast this
    rcases hs with rfl | rfl <;> simp [hc]

def rawIndex (L n : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun j => n-j < j ∧ j ≤ L ∧ n-j ≤ L

def physIndex (L K : ℕ) : Finset ℕ :=
  (range (K+1)).filter fun j => K-j < j ∧ j ≤ L

theorem stateMoment_raw (x : State 2 L) (n s : ℕ) (hs : s=1 ∨ s=3) :
    stateMoment x n s = 2 * ∑ j ∈ rawIndex L n,
      ((2:ℝ)*j-n)^s * x.val (monomial (exTwo (n-j) j) 1) := by
  rw [stateMoment_half x n s hs]
  congr 1
  unfold rawIndex
  rw [sum_filter]
  apply sum_congr rfl
  intro j hj
  by_cases h : n-j < j
  · by_cases h1 : j ≤ L ∧ n-j ≤ L
    · simp [h,h1]
    · have hz := state_out x (n-j) j (by omega)
      simp [h,h1,hz]
  · simp [h]

end
end FQHEResearch.LaughlinE05

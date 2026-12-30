import FQHEResearch.LaughlinE05EvalSym

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset
noncomputable section

def pairPass (x : State 2 L) : Prop :=
  (∀ K ≤ L, ∀ s, s=1 ∨ s=3 → pairOp L K (weightTwo K s) x = 0) ∧
  pairOp L (L+1) (boundaryWeight (L+1)) x = 0

theorem moment_high (x : State 2 L) (n s : ℕ) (hn : 2*L < n) :
    stateMoment x n s = 0 := by
  unfold stateMoment
  apply sum_eq_zero
  intro j hj
  have hj' := mem_range.mp hj
  rw [state_out x (n-j) j (by omega),mul_zero]

theorem moment_boundary (x : State 2 L) (hL : 1 ≤ L) (hx : pairPass x) :
    stateMoment x (L-1) 3 = ((L+1:ℕ):ℝ)^2 * stateMoment x (L-1) 1 := by
  have h1 := moment_bridge x (L-1) 1 (by omega) (by omega) (Or.inl rfl)
  have h3 := moment_bridge x (L-1) 3 (by omega) (by omega) (Or.inr rfl)
  have he : 2*L-(L-1) = L+1 := by omega
  rw [he] at h1 h3
  have hb : pairOp L (L+1) (boundaryWeight (L+1)) =
      pairOp L (L+1) (weightTwo (L+1) 3) -
        ((L+1:ℕ):ℝ)^2 • pairOp L (L+1) (weightTwo (L+1) 1) := by
    exact pairOp_linear L (L+1) _ _ _
  have hh := hx.2
  rw [hb,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at hh
  rw [h1,h3]
  linear_combination -2 * hh

theorem eval_sym_zero (x : State 2 L) (hL : 2 ≤ L) (hx : pairPass x)
    (u v k : ℕ) (hk : L ≤ k+2) :
    x.val (symMono u v * (delta 2 * g 2 3 k)) = 0 := by
  rw [eval_sym x u v k hk]
  let n := k+1+u+v
  change (symFactor n u v * stateMoment x n 1 - stateMoment x n 3) / 4 = 0
  by_cases hn : 2*L < n
  · rw [moment_high x n 1 hn,moment_high x n 3 hn]
    ring
  have hn' : n ≤ 2*L := by omega
  by_cases hb : L ≤ n
  · rw [moment_bridge x n 1 hn' (by omega) (Or.inl rfl),
      moment_bridge x n 3 hn' (by omega) (Or.inr rfl),
      hx.1 _ (by omega) 1 (Or.inl rfl),hx.1 _ (by omega) 3 (Or.inr rfl)]
    ring
  have hn'' : n = L-1 := by dsimp [n] at *; omega
  have hu : u=0 := by dsimp [n] at *; omega
  have hv : v=0 := by dsimp [n] at *; omega
  rw [hn'',moment_boundary x (by omega) hx]
  have he : symFactor (L-1) u v = ((L+1:ℕ):ℝ)^2 := by
    unfold symFactor
    rw [hu,hv]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ L)]
    ring
  rw [he]
  ring

end
end FQHEResearch.LaughlinE05

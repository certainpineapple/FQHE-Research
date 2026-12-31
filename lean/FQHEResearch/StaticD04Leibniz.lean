import FQHEResearch.StaticD04Iterate

/-! Exact binomial rule and norm on a fixed occupation subspace. -/

namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
open scoped InnerProductSpace
noncomputable section

variable {s : ℕ} {u : Axis s} {x : P s}

theorem binomial_step {E : Type} [AddCommMonoid E] (f : ℕ → E) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), n.choose j • f (j+1)) +
      (∑ j ∈ Finset.range (n+1), n.choose j • f j) =
    ∑ j ∈ Finset.range (n+2), (n+1).choose j • f j := by
  rw [Finset.sum_range_succ _ n, Finset.sum_range_succ' _ n, Finset.sum_range_succ' _ (n+1),
    Finset.sum_range_succ _ n]
  simp only [Nat.choose_zero_right,Nat.choose_self,one_smul]
  rw [add_assoc,← add_assoc (f _), add_comm (f _),← add_assoc,← add_assoc,← Finset.sum_add_distrib]
  simp only [Nat.choose_succ_succ, add_smul]

theorem leibniz (v : Axis s) (r : ℕ) (x y : P s) :
    fall v r (x*y) =
      ∑ j ∈ Finset.range (r+1), r.choose j • (fall v j x * fall v (r-j) y) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [fall_succ,ih,map_sum]
    simp only [map_nsmul,lower_mul,smul_add,Finset.sum_add_distrib,← fall_succ]
    refine Eq.trans ?_ (binomial_step (fun j => fall v j x * fall v (r+1-j) y) r)
    congr 1
    · simp
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    rw [show r+1-j = r-j+1 by omega]

theorem fall_vacuum (v : Axis s) (k : ℕ) (hx : lower v x = 0) :
    fall v k x = if k = 0 then x else 0 := by
  cases k with
  | zero => simp
  | succ k => rw [fall_first,hx,map_zero,if_neg (Nat.succ_ne_zero _)]

theorem fall_occupied (hu : dot u u = 1) (n : ℕ) (hx : lower u x = 0) :
    fall u n (linear u ^ n * x) = (n.factorial:ℂ) • x := by
  rw [leibniz,Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · simp [fall_power, Nat.descFactorial_self,hu]
  · intro i hi hne
    have := Finset.mem_range.mp hi
    simp [fall_vacuum u _ hx,show n-i ≠ 0 by omega]

theorem occupied_norm (hu : dot u u = 1) (n : ℕ) (hx : lower u x = 0) :
    ‖linear u ^ n * x‖^2 = n.factorial * ‖x‖^2 := by
  apply Complex.ofReal_injective
  push_cast
  have h := fall_adjoint u n x (linear u ^ n * x)
  rw [fall_occupied hu n hx,inner_smul_right,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at h
  exact h

end
end FQHEResearch.StaticD04

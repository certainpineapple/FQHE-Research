import FQHEResearch.StaticD06Pair

/-! Exact certificates for all high-level equations. Symmetry and the Gram
bound turn stationarity into a global constrained minimum, even at rank loss. -/

namespace FQHEResearch.StaticD06
open StaticD03 StaticD03.TK

def SingleCheck (p j : ℕ) (v : I → ℤ) (d b : ℤ) : Prop :=
  v 0 = d ∧ d ≠ 0 ∧ ∀ i, isum (fun l => gram p j i l * v l) = if i = 0 then b else 0

def JointCheck (p j k : ℕ) (v : I → I → ℤ) (d b : ℤ) : Prop :=
  v 0 0 = d ∧ d ≠ 0 ∧ ∀ i l,
    weight k l * isum (fun r => gram p j i r * v r l) +
    weight j i * isum (fun s => gram p k l s * v i s) =
    if i = 0 ∧ l = 0 then b else 0

instance (p j : ℕ) (v : I → ℤ) (d b : ℤ) :
    Decidable (SingleCheck p j v d b) := by unfold SingleCheck; infer_instance

instance (p j k : ℕ) (v : I → I → ℤ) (d b : ℤ) :
    Decidable (JointCheck p j k v d b) := by unfold JointCheck; infer_instance

variable {p j k : ℕ} {d b : ℤ}

theorem single_solution (v : I → ℤ) (h : SingleCheck p j v d b) :
    e p j = (b : ℝ) / d / j.factorial := by
  let y : Amplitude := fun i => (v i : ℝ) / d
  have hy : y 0 = 1 := by
    change (v 0 : ℝ) / d = 1
    rw [h.1, div_self (Int.cast_ne_zero.mpr h.2.1)]
  have ha (i : I) : matrix (gram p j) y i =
      (if i = 0 then (b : ℝ) else 0) / d := by
    have hh := congrArg (Int.cast (R := ℝ)) (h.2.2 i)
    simpa [matrix, y, ← mul_div_assoc, ← Finset.sum_div, cast_isum] using
      congrArg (fun a : ℝ => a / d) hh
  have hd (x : Amplitude) :
      ∑ i, x i * matrix (gram p j) y i = x 0 * ((b : ℝ) / d) := by
    simp [ha, ite_div, mul_ite]
  unfold e
  congr 1
  refine stationary (single_form p j).nonneg (y := y) hy ?_ ?_
  · rw [single, quad, hd, hy, one_mul]
  · intro x hx
    change x 0 = 1 at hx
    rw [single, quad_sub (gram_symm p j), hd, hx, one_mul]

theorem joint_solution (v : I → I → ℤ) (h : JointCheck p j k v d b) :
    together p j k = (b : ℝ) / d / ((j.factorial : ℝ) * k.factorial) := by
  let y : ProductAmplitude := fun i l => (v i l : ℝ) / d
  have hy : y 0 0 = 1 := by
    change (v 0 0 : ℝ) / d = 1
    rw [h.1, div_self (Int.cast_ne_zero.mpr h.2.1)]
  have ha (i l : I) : action (gram p j) (gram p k) (w j) (w k) y i l =
      (if i = 0 ∧ l = 0 then (b : ℝ) else 0) / d := by
    have hh := congrArg (Int.cast (R := ℝ)) (h.2.2 i l)
    simpa [action, w, matrix, y, ← mul_div_assoc, ← Finset.sum_div,
      ← add_div, cast_isum] using congrArg (fun a : ℝ => a / d) hh
  have hd (x : ProductAmplitude) :
      (∑ i, ∑ l, x i l * action (gram p j) (gram p k) (w j) (w k) y i l) =
        x 0 0 * ((b : ℝ) / d) := by
    simp [ha, ite_div, mul_ite, ite_and]
  unfold together
  congr 1
  refine stationary (coupled_form p j k).nonneg (y := y) hy ?_ ?_
  · have h' := hd y
    rw [joint_dot, hy, one_mul] at h'
    exact h'
  · intro x hx
    change x 0 0 = 1 at hx
    unfold coupled single
    rw [joint_sub (gram_symm p j) (gram_symm p k), hd, hx, one_mul]

end FQHEResearch.StaticD06

import FQHEResearch.ChargedB06Minor

/-! The certificate contains a triangular matrix and the earlier rows
used for each pivot. It need not contain an inverse or any determinant. -/

namespace FQHEResearch.ChargedB06
open Matrix

variable {m : ℕ}

def prior (i : ℕ) (r : Row) := r.all fun t => t.1 < i

def step (n i : ℕ) (u : ℕ → ℕ) (r s : Row) : Bool :=
  checkPivot n i (u i) && prior i s && checkRelation n u r ((i,1)::s)

private theorem prior_zero {s : Row} {i : ℕ} (x : ℕ → F) (hs : prior i s = true)
    (hx : ∀ j < i, x j = 0) : eval x s = 0 := by
  induction s with
  | nil => rfl
  | cons a r ih =>
    obtain ⟨j,c⟩ := a
    simp only [prior, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [eval, hx j hs.1, mul_zero, zero_add, ih hs.2]

private theorem eval_mul (s : Row) (A : ℕ → Fin m → F) (x : Fin m → F) :
    eval (fun i => ∑ j, A i j * x j) s =
      ∑ j, eval (fun i => A i j) s * x j := by
  induction s with
  | nil => simp [eval]
  | cons a r ih =>
    obtain ⟨i,c⟩ := a
    simp only [eval, ih, Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_assoc]

theorem echelon {n : ℕ} (u : ℕ → ℕ) (r s : ℕ → Row)
    (hz : ∀ j, m ≤ j → u j = 0)
    (h : ∀ i < m, step n i u (r i) (s i) = true)
    (v : Fin m → ℂ) (hv : ∀ i : Fin m, ∑ j : Fin m, (entry (r i.val) j.val : ℂ)*v j = 0) :
    v = 0 := by
  have hp (i : ℕ) (hi : i < m) : (checkPivot n i (u i) = true ∧ prior i (s i) = true) ∧
      checkRelation n u (r i) ((i,1)::s i) = true := by
    have hh := h i hi
    simp only [step, Bool.and_eq_true] at hh
    exact hh
  have hu (j k : ℕ) : digit (u j) k ≤ 255 := by
    by_cases hj : j < m
    · exact (pivot (hp j hj).1.1).1 k
    · simp [hz j (by omega), digit]
  apply minor_lift (fun i j : Fin m => entry (r i.val) j.val) _ v hv
  intro x hx
  let A : ℕ → Fin m → F := fun i j => (digit (u i) j.val : F)
  let M : Matrix (Fin m) (Fin m) F := fun i => A i.val
  apply descend M _ _ x
  · have he (i : ℕ) (hi : i < m) : ∑ j, A i j * x j = 0 := by
      induction i using Nat.strong_induction_on with
      | h i ih =>
        have hh := hp i hi
        have h0 : (∑ j, eval (fun k => A k j) ((i,1)::s i) * x j) = 0 := by
          have hs := hx ⟨i,hi⟩
          suffices (∑ j, (entry (r i) j.val : F) * x j) +
              (∑ j, eval (fun k => A k j) ((i,1)::s i) * x j) = 0 by
            rw [show (∑ j, (entry (r i) j.val : F) * x j) = 0 from hs, zero_add] at this
            exact this
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_eq_zero
          intro j _
          rw [← add_mul]
          exact mul_eq_zero_of_left (relation hu hh.2 j.val) _
        rw [← eval_mul, eval, Nat.cast_one, one_mul,
          prior_zero _ hh.1.2 (fun j hj => ih j hj (by omega)), add_zero] at h0
        exact h0
    exact funext (fun i => he i.val i.isLt)
  · intro i j hij
    exact congrArg (fun z : ℕ => (z : F)) ((pivot (hp _ i.isLt).1.1).2.1 j.val hij)
  · intro i
    exact (pivot (hp _ i.isLt).1.1).2.2

end FQHEResearch.ChargedB06

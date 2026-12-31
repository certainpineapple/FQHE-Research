import FQHEResearch.StaticD05CutMinimum

/-! The only nonzero LLL output is the relative holomorphic jet.
A polynomial prefactor suffices for the exponential estimate. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane MvPolynomial StaticD01
noncomputable section

variable {p M : ℕ} {x : P 4}

def size (M : ℕ) (x : P 4) : ℝ := ‖tensor (M+1) x‖^2 / (M+1).factorial

theorem size_nonneg (M : ℕ) (x : P 4) : 0 ≤ size M x := by unfold size; positivity

set_option maxHeartbeats 500000 in
theorem diff_norm (e : Fin 6) (M : ℕ) (x : P 4) :
    ‖tensor M (diff e x)‖^2 ≤ 4 * ‖tensor (M+1) x‖^2 := by
  have h (i) : ‖tensor M (pderiv i x)‖ ≤ ‖tensor (M+1) x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_step]
    exact Finset.single_le_sum (f := fun j => ‖tensor M (pderiv j x)‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [diff_apply,map_sub]
  have ht := (norm_sub_le _ _).trans (add_le_add (h (ends e).2) (h (ends e).1))
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq (by ring)

theorem lowest_get (e : Fin 6) (s : Pattern 4) (x : P 4) :
    get e s false true (lowest x) = 0 ∧ get e s true false (lowest x) = 0 ∧
      get e s true true (lowest x) = 0 := by
  let i := (ends e).1
  let j := (ends e).2
  have hn : i ≠ j := distinct e
  have hi : setPair i j s true false ≠ (fun _ => false) := by
    intro h; simpa [setPair,hn] using congrFun h i
  have hj (a) : setPair i j s a true ≠ (fun _ => false) := by
    intro h; simpa [setPair] using congrFun h j
  exact ⟨if_neg (hj _),if_neg hi,if_neg (hj _)⟩

theorem lowest_rows (p : ℕ) (e : Fin 6) (s : Pattern 4) (x : P 4) :
    row p e s 0 (lowest x) = hol p e (get e s false false) (lowest x) ∧
    ∀ i, i ≠ 0 → row p e s i (lowest x) = 0 := by
  obtain ⟨h1,h2,h3⟩ := lowest_get e s x
  constructor
  · change hol p e (ground e s) _ = _
    unfold hol
    split_ifs <;> simp [ground,mix,h1,h2,h3]
  intro i hi
  fin_cases i
  · exact (hi rfl).elim
  · change hol p e (get e s false true + get e s true false) _ = 0
    unfold hol
    split_ifs <;> simp [h1,h2]
  · change hol p e (get e s true true) _ = 0
    unfold hol
    split_ifs <;> simp [h3]
  · change mid e (mix e s (lowest x) + diff e (get e s true true (lowest x))) = 0
    simp [mix,h1,h2,h3]

theorem bare_absent (e : Fin 6) (s : Pattern 4) (p : ℕ) (x : P 4)
    (h : setPair (ends e).1 (ends e).2 s false false ≠ (fun _ => false)) :
    row p e s 0 (lowest x) = 0 := by
  have hz : get e s false false (lowest x) = 0 := if_neg h
  rw [(lowest_rows p e s x).1]
  unfold hol
  split_ifs <;> simp [hz]

end
end FQHEResearch.StaticD05.Four

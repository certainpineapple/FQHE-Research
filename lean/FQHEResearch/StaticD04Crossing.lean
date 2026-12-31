import FQHEResearch.StaticD04CrossTerm

/-! Complete crossing estimate by Cauchy–Schwarz and two different
Vandermonde sums. The proof permits entangled spectator modes. -/

namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial StaticD07
open scoped InnerProductSpace
noncomputable section

theorem sum_root_bound {I : Type} (S : Finset I) (a b : I → ℝ) (z : I → ℂ) (c : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : 0 ≤ c)
    (hz : ∀ i ∈ S, ‖z i‖^2 ≤ a i * b i * c) :
    ‖∑ i ∈ S, z i‖^2 ≤ (∑ i ∈ S, a i) * (∑ i ∈ S, b i) * c := by
  have hi (i) (h : i ∈ S) :
      ‖z i‖ ≤ Real.sqrt (a i) * Real.sqrt (b i) * Real.sqrt c := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (ha i),Real.sq_sqrt (hb i),Real.sq_sqrt hc]
    exact hz i h
  have ht := (norm_sum_le S z).trans (Finset.sum_le_sum hi)
  rw [← Finset.sum_mul] at ht
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
  rw [mul_pow,Real.sq_sqrt hc]
  apply mul_le_mul_of_nonneg_right _ hc
  simpa only [Real.sq_sqrt (ha _), Real.sq_sqrt (hb _)] using
    Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (a i)) (fun i => Real.sqrt (b i))

variable {s r n t D : ℕ} {u v : Axis s} {x y : P s} {b : ℝ}

theorem enlarge (ht : t ≤ D) (hr : r ≤ n) (hb : 0 ≤ b) :
    ((n+t).choose r:ℝ) * (n+t).choose t * b^(n-r) ≤ tauTerm b D n r := by
  have h₁ : (n+t).choose r ≤ (n+D).choose r := Nat.choose_le_choose _ (by omega)
  have h₂ : (n+t).choose t ≤ (n+D).choose D := by
    calc
      (n+t).choose t = (t+n).choose t := by rw [Nat.add_comm n t]
      _ = (t+n).choose n := by rw [Nat.choose_symm_add]
      _ ≤ (D+n).choose n := Nat.choose_le_choose _ (by omega)
      _ = (D+n).choose D := by symm; rw [Nat.choose_symm_add]
      _ = (n+D).choose D := by rw [Nat.add_comm n D]
  have h₃ : n.choose r ≤ (n+D).choose r := Nat.choose_le_choose _ (by omega)
  unfold tauTerm
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [le_div_iff₀ (by exact_mod_cast Nat.choose_pos hr : (0:ℝ) < n.choose r)]
  rw [sq,← mul_assoc,mul_comm ((n+t).choose r:ℝ)]
  gcongr

theorem crossing (hu : dot u u = 1) (hv : dot v v = 1) (hb : 1-(dot u v)^2 = b)
    (ht : t ≤ D) (hr : r ≤ n) (hx : x.IsHomogeneous (n+t-r)) (hy : y.IsHomogeneous t)
    (hx₀ : lower u x = 0) (hy₀ : lower v y = 0) :
    ‖⟪linear u ^ r * x,linear v ^ n * y⟫_ℂ‖^2 ≤
      tauTerm b D n r * ‖linear u ^ r * x‖^2 * ‖linear v ^ n * y‖^2 := by
  have hp := (dot_pos (v-dot u v • u)).trans_eq ((transverse_square v u hu hv).trans hb)
  rw [matrix_element]
  refine (sum_root_bound _ (leftCount n t r) (rightCount n (n+t-r) r) _
    (b^(n-r) * ‖linear u ^ r * x‖^2 * ‖linear v ^ n * y‖^2)
    (fun _ => by unfold leftCount; positivity) (fun _ => by unfold rightCount; positivity)
    (by positivity) (fun _ hj => crossing_square hu hv hb
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hr hx hy hx₀ hy₀)).trans ?_
  simp only [leftCount,rightCount]
  rw [vandermonde,split_sum hr,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (enlarge ht hr hp) (sq_nonneg _)) (sq_nonneg _)

end
end FQHEResearch.StaticD04

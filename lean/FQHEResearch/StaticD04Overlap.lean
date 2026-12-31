import FQHEResearch.StaticD04MatrixElement
import FQHEResearch.StaticD04Combinatorics

/-! First bound of D.19. The Leibniz expansion controls the entire
matrix element, without choosing a basis in the spectator modes. -/

namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial StaticD07
open scoped InnerProductSpace
noncomputable section

variable {s n t D : ℕ} {u v : Axis s} {x y : P s} {ρ : ℝ}

theorem equal_degrees (hu : dot u u = 1) (hv : dot v v = 1) (k : ℕ)
    (hx : x.IsHomogeneous t) (hy : y.IsHomogeneous t) :
    ‖fall v k x‖ * ‖fall u k y‖ ≤ (t.descFactorial k:ℝ) * ‖x‖ * ‖y‖ := by
  have hf := fall_norm v k hx
  have hg := fall_norm u k hy
  rw [hv,one_pow,one_mul] at hf
  rw [hu,one_pow,one_mul] at hg
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (mul_le_mul hf hg (sq_nonneg _) (by positivity)).trans_eq (by ring)

theorem occupied_product (hu : dot u u = 1) (hv : dot v v = 1) (n : ℕ)
    (hx : lower u x = 0) (hy : lower v y = 0) :
    ‖linear u ^ n * x‖ * ‖linear v ^ n * y‖ = (n.factorial:ℝ) * ‖x‖ * ‖y‖ := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, occupied_norm hu n hx, occupied_norm hv n hy]
  ring

theorem overlap_term (hu : dot u u = 1) (hv : dot v v = 1)
    (hx : x.IsHomogeneous t) (hy : y.IsHomogeneous t) (hd : t ≤ D)
    (hc : |dot u v| ≤ ρ) {i : ℕ} (hi : i ≤ n) :
    ‖summand u v n n x y (n-i)‖ ≤ etaTerm ρ D n i * ((n.factorial:ℝ)*‖x‖*‖y‖) := by
  have h := summand_le u v n n x y (n-i)
  rw [Nat.sub_sub_self hi, Nat.choose_symm hi] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (equal_degrees hu hv _ hx hy)
    (by positivity)).trans ?_)
  rw [show (n.choose i:ℝ) * n.descFactorial (n-i) * |dot u v|^(n-i) *
      ((t.descFactorial i:ℝ)*‖x‖*‖y‖) =
      (n.choose i:ℝ)*((n.descFactorial (n-i):ℝ)*t.descFactorial i) *
        |dot u v|^(n-i)*‖x‖*‖y‖ by ring]
  have hf := falling_pair (Nat.sub_le n i) t
  rw [Nat.sub_sub_self hi] at hf
  rw [hf,etaTerm]
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans hc
  calc
    _ = (n.choose i:ℝ)*t.choose i*|dot u v|^(n-i)*((n.factorial:ℝ)*‖x‖*‖y‖) := by ring
    _ ≤ _ := by gcongr; exact Nat.choose_le_choose _ hd

theorem overlap (hu : dot u u = 1) (hv : dot v v = 1) (hx : x.IsHomogeneous t)
    (hy : y.IsHomogeneous t) (hx₀ : lower u x = 0) (hy₀ : lower v y = 0)
    (hc : |dot u v| ≤ ρ) (hd : t ≤ D) (hn : D ≤ n) :
    ‖⟪linear u ^ n * x,linear v ^ n * y⟫_ℂ‖ ≤
      eta ρ D n * (‖linear u ^ n * x‖ * ‖linear v ^ n * y‖) := by
  rw [matrix_element, ← Finset.sum_range_reflect, occupied_product hu hv n hx₀ hy₀]
  refine (norm_sum_le _ _).trans ?_
  have he : eta ρ D n = ∑ i ∈ Finset.range (n+1), etaTerm ρ D n i := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn)) ?_
    intro i _ hi
    have h : D < i := by simpa using hi
    simp [etaTerm,Nat.choose_eq_zero_of_lt h]
  rw [he,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have := Finset.mem_range.mp hi
  simp only [Nat.add_sub_cancel]
  exact overlap_term hu hv hx hy hd hc (by omega)

end
end FQHEResearch.StaticD04

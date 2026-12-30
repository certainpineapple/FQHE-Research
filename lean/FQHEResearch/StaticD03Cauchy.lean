import FQHEResearch.StaticD03Moving

/-! Vanishing of off-diagonal matrix elements, with no lower spectral
bound and no comparison between the two moving frequencies. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Filter Topology
noncomputable section

theorem measure_symm (N : ℕ) (u v : Powers) : measure N u v = measure N v u := by
  have he : gram N u v = gram N v u := by
    unfold gram
    congr 1
    funext x
    rw [mul_comm]
  simp only [measure, he, eq_comm (a := charge u) (b := charge v)]

theorem measure_bounds (N : ℕ) (u v : Powers) (x y : ℝ) :
    |x * y * measure N u v| ≤
      (x*x*measure N u u + y*y*measure N v v)/2 := by
  have ht (a : ℝ) := measure_psd N (Fin 2) ![u,v] ![x,a]
  simp only [quad, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at ht
  have h₁ := ht y
  have h₂ := ht (-y)
  rw [measure_symm N v u] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

def moveJet (q : Bool) (u : Product) (k h : ℕ) (i : Split k h) (N : ℕ) :=
  changeScale N (opposite q u) * pieceJet N k h (moving q u N) i

def movePower (q : Bool) (u : Product) (k h : ℕ) (i : Split k h) (N : ℕ) :=
  profileJet k h (moving q u N) i

theorem mixed_term_decay (q r : Bool) (u v : Product) (k h : ℕ) (i j : Split k h) :
    Tendsto (fun N => moveJet q u k h i N * moveJet r v k h j N *
      measure N (movePower q u k h i N) (movePower r v k h j N)) atTop (𝓝 0) := by
  have ht := ((moving_decay q u k h i).add (moving_decay r v k h j)).div_const 2
  rw [zero_add, zero_div] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_const_nhds.squeeze' ht (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun N => by rw [Real.norm_eq_abs]; exact measure_bounds N _ _ _ _)

theorem ordered_decay (q r : Bool) (u v : Product) (k h : ℕ) :
    Tendsto (fun N => changeScale N (opposite q u) * changeScale N (opposite r v) *
      orderedJet N k h (moving q u N) (moving r v N)) atTop (𝓝 0) := by
  have ht := tendsto_finset_sum Finset.univ fun (i : Split k h) _ =>
    tendsto_finset_sum Finset.univ fun (j : Split k h) _ => mixed_term_decay q r u v k h i j
  simp only [Finset.sum_const_zero] at ht
  apply ht.congr
  intro N
  simp only [orderedJet, Finset.mul_sum, moveJet, movePower]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end
end FQHEResearch.StaticD03.Sphere
import FQHEResearch.StaticD03EnergyZero

/-! The trace dominates the energy in an orthogonal, unnormalized basis.
Positivity alone suffices, since the two polar cross terms are summed. -/

namespace FQHEResearch.StaticD07
open StaticD03
noncomputable section

variable {ι : Type} [Fintype ι] (K : ι → ι → ℝ)

def bil (x y : ι → ℝ) := ∑ i, ∑ j, x i * K i j * y j

theorem bil_sub (x y z : ι → ℝ) (c : ℝ) :
    bil K (x - c • y) (x - c • z) =
    bil K x x - c * bil K x z - c * bil K y x + c ^ 2 * bil K y z := by
  simp only [bil, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem trace_bound (g : ι → ℝ) (hg : ∀ i, 0 < g i)
    (h : ∀ x, 0 ≤ bil K x x) (x : ι → ℝ) :
    bil K x x ≤ (∑ i, K i i / g i) * mass g x := by
  classical
  by_cases hx : ∃ i, x i ≠ 0
  case neg =>
    have hz (i) : x i = 0 := Classical.byContradiction fun h => hx ⟨i,h⟩
    simp [mass, bil, hz]
  have hm := mass_pos hg hx
  let u (i : ι) (j : ι) := if i = j then (1:ℝ) else 0
  have row (i : ι) : bil K (u i) x = ∑ j, K i j * x j := by
    simp [bil, u, ite_mul]
  have col (i : ι) : bil K x (u i) = ∑ j, x j * K j i := by
    simp [bil, u, mul_ite]
  have diag (i : ι) : bil K (u i) (u i) = K i i := by simp [bil, u, ite_mul, mul_ite]
  have ht (i : ι) : x i * (∑ j, K i j * x j) + (∑ j, x j * K j i) * x i ≤
      K i i / g i * mass g x + g i * x i ^ 2 * (bil K x x / mass g x) := by
    have hp := h (u i - (g i * x i / mass g x) • x)
    rw [bil_sub, diag, row, col] at hp
    have hi := hg i
    field_simp at hp ⊢
    rw [← zero_div (mass g x * mass g x ^ 2),
      div_le_div_iff_of_pos_right (by positivity)] at hp
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hm
    linarith
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ => ht i
  have hc : (∑ i, (∑ j, x j * K j i) * x i) = bil K x x := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    rfl
  have hr : (∑ i, x i * ∑ j, K i j * x j) = bil K x x := by
    simp only [bil, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_add_distrib, hr, hc, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, show (∑ i, g i * x i ^ 2) = mass g x from rfl,
    mul_div_cancel₀ _ hm.ne'] at hl
  linarith

end
end FQHEResearch.StaticD07

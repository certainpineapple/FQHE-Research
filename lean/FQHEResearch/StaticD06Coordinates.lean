import FQHEResearch.StaticD06Pair

/-! The two high amplitudes in (D.46). The third entry of the scaled
basis carries metric 4ab, so β = ab x₂. -/

namespace FQHEResearch.StaticD06
open StaticD03
noncomputable section

def cost (u v α β : ℝ) : ℝ := (1 - α - β)^2 + α^2/u + β^2/v

theorem cost_min {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (α β : ℝ) :
    cost u v (u / (1+u+v)) (v / (1+u+v)) ≤ cost u v α β := by
  let D := 1 + u + v
  have hD : 0 < D := by unfold D; positivity
  have he : cost u v α β - cost u v (u/D) (v/D) =
      (α - u/D + (β - v/D))^2 + (α - u/D)^2/u + (β - v/D)^2/v := by
    unfold cost
    field_simp
    unfold D
    ring
  apply sub_nonneg.mp
  rw [show 1 + u + v = D from rfl, he]
  positivity

def alpha (j : ℕ) (x : Amplitude) := (j+1:ℝ) * (x 1 - 2*(j+2:ℝ)*x 2)
def beta (j : ℕ) (x : Amplitude) := (j+1:ℝ)*(j+2)*x 2

def lift (j : ℕ) (r s : ℝ) : Amplitude :=
  ![1, (r+2*s)/(j+1:ℝ), s/((j+1:ℝ)*(j+2))]

theorem alpha_lift (j : ℕ) (r s : ℝ) : alpha j (lift j r s) = r := by
  simp [alpha, lift]
  field_simp
  <;> ring

theorem beta_lift (j : ℕ) (r s : ℝ) : beta j (lift j r s) = s := by
  simp [beta, lift]
  field_simp

def u (j : ℕ) := ((j:ℝ)+1)^2 / 4
def v (p j : ℕ) := ((j:ℝ)+1)^2 * ((j:ℝ)+2)^2 / (if j + 4 ≤ p - 1 then 24 else 8)

theorem u_pos (j : ℕ) : 0 < u j := by unfold u; positivity

theorem v_pos (p j : ℕ) : 0 < v p j := by unfold v; split <;> positivity

theorem single_cost {p j : ℕ} (hj : j + 2 ≤ p - 1) {x : Amplitude} (hx : x ∈ oneLow) :
    single p j x = (2:ℝ)^j * cost (u j) (v p j) (alpha j x) (beta j x) := by
  change x 0 = 1 at hx
  rw [single_eq, if_pos hj, hx]
  congr 1
  unfold cost u v alpha beta
  split_ifs <;> field_simp <;> ring

theorem mass_lift (j : ℕ) (r s : ℝ) :
    mass (w j) (lift j r s) = (j.factorial : ℝ) *
      (1 + (r+2*s)^2/(j+1:ℝ) + 4*s^2/((j+1:ℝ)*(j+2))) := by
  simp [mass, w, weight, metric, lift, Fin.sum_univ_succ]
  field_simp
  <;> ring

end
end FQHEResearch.StaticD06

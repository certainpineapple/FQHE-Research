import FQHEResearch.StaticD03Gate
import FQHEResearch.StaticD03Beta

/-! Real radial Gram representation of the fixed angular Fourier blocks. -/

namespace FQHEResearch.StaticD03.Chart
open Filter Topology MeasureTheory StaticD01
noncomputable section

def radialWave (N : ℕ) (u : Powers) : C(Axis, ℝ) :=
  ⟨fun x => (Real.sqrt (N*x.val))^(u.z+u.bar) *
    (Real.sqrt (1-x.val))^(2*N+4-(u.z+u.bar)), by fun_prop⟩

def charge (u : Powers) : ℤ := (u.z:ℤ) - u.bar

theorem radial_product {N : ℕ} {u v : Powers} (hu : u.z+u.bar ≤ 2*N+4)
    (hv : v.z+v.bar ≤ 2*N+4) (hc : charge u = charge v) (x : Axis) :
    radialWave N u x * radialWave N v x =
      ((N:ℝ)*x.val)^(u.z+v.bar) * (1-x.val)^(2*N+4-(u.z+v.bar)) := by
  unfold charge at hc
  simp only [radialWave, ContinuousMap.coe_mk]
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add,
    show u.z+u.bar+(v.z+v.bar) = 2*(u.z+v.bar) by omega,
    show 2*N+4-(u.z+u.bar)+(2*N+4-(v.z+v.bar)) = 2*(2*N+4-(u.z+v.bar)) by omega,
    pow_mul, pow_mul, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) x.prop.1),
    Real.sq_sqrt (sub_nonneg.mpr x.prop.2)]

def gram (N : ℕ) (u v : Powers) :=
  ∫ x : Axis, radialWave N u x * radialWave N v x ∂uniform

theorem moment_flux {N : ℕ} (hn : 0 < N) {u v : Powers}
    (hu : u.z+u.bar ≤ 2*N+4) (hv : v.z+v.bar ≤ 2*N+4) :
    moment u v (1/N) = (N:ℝ) * gram N u v *
      (if charge u = charge v then 1 else 0) := by
  by_cases he : charge u = charge v
  · have h : u.z + v.bar = u.bar + v.z := by unfold charge at he; omega
    rw [moment, if_pos h, if_pos he, mul_one, radial_uniform hn (by omega), gram]
    simp_rw [radial_product hu hv he, mul_pow, mul_assoc ((N:ℝ)^_)]
    rw [integral_const_mul, pow_succ', mul_assoc, show
      2*N+5-(u.z+v.bar+1) = 2*N+4-(u.z+v.bar) by omega]
  · have h : u.z + v.bar ≠ u.bar + v.z := by unfold charge at he; omega
    simp [moment, he, h]

theorem gram_nonneg (N : ℕ) {ι : Type} [Fintype ι] (u : ι → Powers) (x : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * gram N (u i) (u j) * x j := by
  let f (i : ι) := ContinuousMap.toLp 2 uniform ℝ (radialWave N (u i))
  have h := real_inner_self_nonneg (x := ∑ i, x i • f i)
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right] at h
  refine le_trans h (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : @inner ℝ _ _ (f j) (f i) = gram N (u i) (u j) :=
    ContinuousMap.inner_toLp (𝕜 := ℝ) uniform _ _
  rw [he]
  ring

end
end FQHEResearch.StaticD03.Chart
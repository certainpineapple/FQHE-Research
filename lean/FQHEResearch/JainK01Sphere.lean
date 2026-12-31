import FQHEResearch.JainSphereProjectionActual
import Mathlib.Tactic.FinCases

/-! Paper II, Appendix A. Orthogonal projection of a degree M+2
holomorphic monomial times a spin-one conjugate monomial. -/

namespace FQHEResearch.JainK01Sphere
open FQHEResearch.JainSphereChart FQHEResearch.JainProjectionWeights
open FQHEResearch.JainSphereProjectionActual

noncomputable def rowInput (M k : ℕ) (r : Fin 3) : ℝ → ℝ → ℂ :=
  fun x φ => star (hol (2-r.val) r.val x φ) * hol (M+2-k) k x φ

noncomputable def basisCoeff (M k : ℕ) (r : Fin 3) (x : Fin (M+1)) : ℂ :=
  projectedCoeff (M-x.val) x.val (rowInput M k r)

noncomputable def scale (M : ℕ) : ℂ := ((M : ℂ)+2)*((M : ℂ)+3)

noncomputable def weight (M : ℕ) (r : Fin 3) (x : ℂ) : ℂ :=
  if r.val = 0 then (M+1-x)*(M+2-x)
  else if r.val = 1 then (x+1)*(M+1-x) else (x+1)*(x+2)

theorem scale_ne (M : ℕ) : scale M ≠ 0 := by
  have h (t : ℕ) (ht : 0 < t) : (M : ℂ) + t ≠ 0 := by
    exact_mod_cast (show M + t ≠ 0 by omega)
  simpa [scale] using mul_ne_zero (h 2 (by decide)) (h 3 (by decide))

theorem overlap (M k : ℕ) (r : Fin 3) (x : Fin (M+1)) :
    chartInner (hol (M-x.val) x.val) (rowInput M k r) =
      if x.val + r.val = k then (sphereNorm (M+2-k) k : ℂ) else 0 := by
  unfold rowInput hol
  simp_rw [chartMode_conj,chartMode_mul]
  split
  next h =>
    rw [show -(r.val : ℤ) + k = (x.val : ℤ) by omega]
    apply modeInner_diag <;> omega
  next h => apply modeInner_offdiag; omega

private theorem norm_scaled (m a : ℕ) (r : Fin 3) :
    scale (m+a) * (sphereNorm (m+(2-r.val)) (a+r.val) : ℂ) =
      weight (m+a) r a * (sphereNorm m a : ℂ) := by
  have hu (i j : ℕ) :
      ((i : ℂ)+j+2)*(sphereNorm (i+1) j : ℂ) = ((i : ℂ)+1)*(sphereNorm i j : ℂ) := by
    exact_mod_cast sphereNorm_u_scaled i j
  have hv (i j : ℕ) :
      ((i : ℂ)+j+2)*(sphereNorm i (j+1) : ℂ) = ((j : ℂ)+1)*(sphereNorm i j : ℂ) := by
    exact_mod_cast sphereNorm_v_scaled i j
  have hm : (m : ℂ)+a+3 = (↑(m+1) : ℂ)+a+2 := by push_cast; ring
  have ha : (m : ℂ)+a+3 = (m : ℂ)+↑(a+1)+2 := by push_cast; ring
  fin_cases r
  · norm_num [scale,weight]
    rw [mul_assoc, hm, hu (m+1), mul_left_comm, hu m]
    push_cast
    ring
  · norm_num [scale,weight]
    rw [mul_assoc, hm, hv (m+1), mul_left_comm, hu m]
    ring
  · norm_num [scale,weight]
    rw [mul_assoc, ha, hv m (a+1), mul_left_comm, hv m]
    push_cast
    ring

/-- (A.1) for every output basis vector, including mismatches and
both forbidden boundaries. -/
theorem actual_projection (M k : ℕ) (r : Fin 3) (x : Fin (M+1)) :
    scale M * basisCoeff M k r x =
      if x.val + r.val = k then weight M r x.val else 0 := by
  rw [basisCoeff,projectedCoeff,overlap,hol_norm_actual]
  split
  next h =>
    rw [← mul_div_assoc]
    apply (div_eq_iff (by exact_mod_cast sphereNorm_ne (M-x.val) x.val :
      (sphereNorm (M-x.val) x.val : ℂ) ≠ 0)).mpr
    have e := norm_scaled (M-x.val) x.val r
    rw [show M-x.val+x.val=M by omega,show M-x.val+(2-r.val)=M+2-k by omega,h] at e
    exact e
  next => rw [zero_div,mul_zero]

end FQHEResearch.JainK01Sphere

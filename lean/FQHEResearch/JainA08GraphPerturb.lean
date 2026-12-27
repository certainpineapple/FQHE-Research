import FQHEResearch.JainA08GraphParity

/-! A single infinitesimal parameter (over the integers) extracts the first
possible coefficient after pair substitution. -/

open Polynomial
open scoped BigOperators
namespace FQHEResearch.JainA08Graph
variable {h r : ℕ} {π : Equiv.Perm (Vertex h r)}

noncomputable def line (v : Vertex h r) : Polynomial ℤ :=
  C (center v : ℤ) + X * C (offset v : ℤ)

noncomputable def reading (π : Equiv.Perm (Vertex h r)) : Polynomial ℤ :=
  raw (fun v => line (π.symm v))

theorem paired_of_reading (hne : reading π ≠ 0) : Paired π := by
  intro s
  have h : line (π.symm (π (coreA s))) = line (π.symm (π (coreB s))) := by
    rw [π.symm_apply_apply, π.symm_apply_apply]; rfl
  exact ⟨gap_zero (z := fun v => line (π.symm v)) hne h,
    gap_zero (z := fun v => line (π.symm v)) hne h.symm⟩

def off (π : Equiv.Perm (Vertex h r)) (u : Vertex h r) : ℤ := offset (π.symm u)

noncomputable def stripped (π : Equiv.Perm (Vertex h r)) (u v : Vertex h r) : Polynomial ℤ :=
  if lab π u = lab π v then C (off π u - off π v)
  else line (π.symm u) - line (π.symm v)

def lead (π : Equiv.Perm (Vertex h r)) (u v : Vertex h r) : ℤ :=
  if lab π u = lab π v then off π u - off π v else (lab π u : ℤ) - lab π v

noncomputable def localOrder (π : Equiv.Perm (Vertex h r)) (u v : Vertex h r) :=
  if lab π u = lab π v then wt u v else 0

private theorem line_factor (π : Equiv.Perm (Vertex h r)) (u v : Vertex h r) :
    (line (π.symm u) - line (π.symm v)) ^ wt u v =
      X ^ localOrder π u v * stripped π u v ^ wt u v := by
  unfold stripped localOrder
  split
  · rename_i h
    unfold lab at h
    rw [← mul_pow]
    simp [line, h, off, mul_sub]
  · simp

private theorem stripped_const (π : Equiv.Perm (Vertex h r)) (u v : Vertex h r) :
    constantCoeff (stripped π u v) = lead π u v := by
  unfold lead stripped
  split <;> simp [line, lab]

private theorem order_eq (π : Equiv.Perm (Vertex h r)) :
    (∑ u, ∑ v, localOrder π u v) = cost π := by
  rw [← Equiv.sum_comp π]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Equiv.sum_comp π]
  simp only [localOrder, lab_apply, fused]

theorem reading_factor (π : Equiv.Perm (Vertex h r)) :
    reading π = X ^ cost π * (∏ u, ∏ v, stripped π u v ^ wt u v) := by
  unfold reading raw
  simp only [line_factor, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, order_eq]

theorem leading_coeff (ht : Tight π) :
    (reading π).coeff (budget h) = ∏ u, ∏ v, lead π u v ^ wt u v := by
  rw [reading_factor, ht.cost_eq_budget, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
  change constantCoeff (∏ u, ∏ v, stripped π u v ^ wt u v) = _
  simp only [map_prod, map_pow, stripped_const]

theorem nonminimal_zero (hn : ¬ Tight π) : (reading π).coeff (budget h) = 0 := by
  by_cases hz : reading π = 0
  · simp [hz]
  have hlt := lt_of_not_ge fun hle => hn ((paired_of_reading hz).tight_of_le hle)
  rw [reading_factor]
  exact (Polynomial.X_pow_dvd_iff.mp (dvd_mul_right _ _)) _ hlt

end FQHEResearch.JainA08Graph

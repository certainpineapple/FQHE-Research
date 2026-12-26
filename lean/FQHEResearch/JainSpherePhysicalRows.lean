import FQHEResearch.JainSphereProjectionActual

namespace FQHEResearch.JainSpherePhysicalRows
open FQHEResearch.JainSphereChart
open FQHEResearch.JainSphereProjectionActual

/-- Actual one-particle state after multiplication by one
anti-holomorphic full-shell coordinate, at total holomorphic
degree M+1. upper=true is bar-u, false is bar-v. -/
noncomputable def rowInput (M k : ℕ) (upper : Bool) : ℝ → ℝ → ℂ :=
  fun x φ => if upper then star (hol 1 0 x φ)*hol (M+1-k) k x φ
    else star (hol 0 1 x φ)*hol (M+1-k) k x φ

noncomputable def basisProjectionCoeff (M k : ℕ) (upper : Bool) (b : Fin (M+1)) : ℂ :=
  projectedCoeff (M-b.val) b.val (rowInput M k upper)

/-- Actual projected coefficient in EVERY LLL degree-M monomial,
including the forbidden negative-exponent boundary cases. This is
physical Eq9 (common scalar M+2), proved via actual integrals, not
only diagonal norm ratios. -/
theorem actual_row_all_basis (M k : ℕ) (hk : k≤M+1) (upper : Bool)
    (b : Fin (M+1)) :
    (((M : ℝ)+2 : ℝ) : ℂ)*basisProjectionCoeff M k upper b =
      if upper then (if b.val=k then ((M : ℝ)+1-(k : ℝ) : ℝ) else 0)
      else (if b.val+1=k then (k : ℝ) else 0) := by
  classical
  have hb : b.val≤M := Nat.le_of_lt_succ b.isLt
  cases upper
  · by_cases hmatch : b.val+1=k
    · have he : M+1-k=M-b.val := by omega
      unfold basisProjectionCoeff rowInput
      simp only [Bool.false_eq_true,if_false,if_pos hmatch]
      rw [he,← hmatch,actual_projection_v]
      have hd : ((M-b.val : ℕ) : ℝ)+(b.val : ℝ)+2=(M : ℝ)+2 := by
        rw [Nat.cast_sub hb]
        ring
      rw [hd]
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp [show (M:ℝ)+2≠0 by positivity] <;> ring
    · unfold basisProjectionCoeff projectedCoeff rowInput
      simp only [Bool.false_eq_true,if_false,if_neg hmatch]
      have hz : chartInner (hol (M-b.val) b.val)
        (fun x φ=>star (hol 0 1 x φ)*hol (M+1-k) k x φ)=0 := by
        simp_rw [anti_v]
        apply modeInner_offdiag
        intro h
        apply hmatch
        omega
      rw [hz,zero_div,mul_zero]; simp
  · by_cases hmatch : b.val=k
    · have he : M+1-k=M-b.val+1 := by omega
      unfold basisProjectionCoeff rowInput
      simp only [if_true,if_pos hmatch]
      rw [he,← hmatch,actual_projection_u]
      have hd : ((M-b.val : ℕ) : ℝ)+(b.val : ℝ)+2=(M : ℝ)+2 := by
        rw [Nat.cast_sub hb]
        ring
      rw [hd,Nat.cast_sub hb]
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp [show (M:ℝ)+2≠0 by positivity] <;> ring
    · unfold basisProjectionCoeff projectedCoeff rowInput
      simp only [if_true,if_neg hmatch]
      have hz : chartInner (hol (M-b.val) b.val)
        (fun x φ=>star (hol 1 0 x φ)*hol (M+1-k) k x φ)=0 := by
        simp_rw [anti_u]
        apply modeInner_offdiag
        exact_mod_cast hmatch
      rw [hz,zero_div,mul_zero]; simp

end FQHEResearch.JainSpherePhysicalRows

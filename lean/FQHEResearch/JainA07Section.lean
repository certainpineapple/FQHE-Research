import FQHEResearch.JainA07Divided
import FQHEResearch.JainA07Area

/-! Eq. (104). Local matrix elements from a normalized coherent
section, with normalization written outside the cross product. -/

open scoped ComplexConjugate
namespace FQHEResearch.JainA07
open JainA02PhysicalHilbert JainA06

variable {k M : ℕ} (q : Direction k M)

noncomputable def coherent (f : H k M) :=
  sectionValue (spin2 q) (read q f)

noncomputable def localPair (f g : H k M) (x t : ℝ) :=
  (((spin2 q:ℂ)+1) / Z q) * (conj (coherent q f x t) * coherent q g x t)

theorem regular_local (f g : H k M) : Regular (localPair q f g) :=
  (regular_pair (spin2 q) (read q f) (read q g)).const_mul _

theorem local_resolution (f g : H k M) :
    sphere (localPair q f g) = @inner ℂ _ _ f (pick q g) := by
  unfold localPair coherent
  rw [sphere_const_mul,div_eq_inv_mul,mul_assoc,sphere_pair,Finset.mul_sum,pick,inner_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [inner_smul_right,← inner_conj_symm]
  change _ = _ * conj (read q f s)
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

noncomputable def coord (x t : ℝ) := phase t * (Real.sqrt x:ℂ) / (Real.sqrt (1-x):ℂ)

noncomputable def taylorPairing (f : H k M) (w : ℂ) :=
  ∑ s ∈ Finset.range (spin2 q+1), w^s * read q f s

/-- The affine polynomial times its spinor factor. Homogeneous
evaluation above supplies the value even when x = 1. -/
theorem coherent_affine (f : H k M) {x : ℝ} (hx : x < 1) (t : ℝ) :
    coherent q f x t = (Real.sqrt (1-x):ℂ)^spin2 q * taylorPairing q f (coord x t) := by
  have hn : (Real.sqrt (1-x):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (sub_pos.mpr hx)).ne'
  rw [coherent,sectionValue,angular,taylorPairing,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hle : s ≤ spin2 q := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
  rw [amplitude,coord,div_pow,mul_pow,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow]
  conv_rhs => lhs; rw [← Nat.sub_add_cancel hle,pow_add]
  field_simp
  ring

end FQHEResearch.JainA07
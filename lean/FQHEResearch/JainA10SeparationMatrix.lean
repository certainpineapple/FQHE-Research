import FQHEResearch.JainA10SeparationExpansion

/-! The coefficient matrix (A.12) and its dual polynomial. Rows and
columns keep their different physical index types. -/

open Polynomial
namespace FQHEResearch.JainA10Separation
noncomputable section
open Matrix
variable {ι : Type*} {a d r : ℕ}

/-- The zero convention for ℓ < j is built into Nat.choose. -/
def hermiteB (d a r : ℕ) (z : ι → ℂ) : Matrix (Fin a) (ι × Fin r) ℂ :=
  Matrix.of fun l b => (d.choose l.val : ℂ) / (d.choose b.2.val : ℂ) *
    (l.val.choose b.2.val : ℂ) * (z b.1)^(l.val-b.2.val)

theorem column_coeff {l j : ℕ} (hl : l ≤ d) (x : ℂ) :
    (jetColumn d j x).coeff l =
      (d.choose l : ℂ)/(d.choose j : ℂ) * (l.choose j : ℂ) * x^(l-j) := by
  rw [jetColumn, coeff_X_pow_mul']
  by_cases hj : j ≤ l
  · have hb := choose_ne (hj.trans hl)
    have h : (d.choose l : ℂ) * (l.choose j : ℂ) =
        (d.choose j : ℂ) * ((d-j).choose (l-j) : ℂ) := by
      exact_mod_cast Nat.choose_mul hl hj
    have he := coeff_affine_pow 1 x (Nat.sub_le_sub_right hl j)
    rw [map_one, one_pow, mul_one] at he
    rw [if_pos hj, he, div_mul_eq_mul_div, h, mul_div_cancel_left₀ _ hb]
  · rw [if_neg hj,Nat.choose_eq_zero_of_lt (lt_of_not_ge hj),Nat.cast_zero,mul_zero,zero_mul]

theorem hermiteB_entry (z : ι → ℂ) (hd : a ≤ d) (l : Fin a) (b : ι × Fin r) :
    hermiteB d a r z l b = (jetColumn d b.2.val (z b.1)).coeff l.val :=
  (column_coeff (l.isLt.le.trans hd) _).symm

def dualPoly (d : ℕ) (v : Fin a → ℂ) : ℂ[X] :=
  ∑ l, ((d.choose l.val : ℂ) * v l) • X^l.val

theorem dualPoly_coeff (d : ℕ) (v : Fin a → ℂ) (l : Fin a) :
    (dualPoly d v).coeff l.val = (d.choose l.val : ℂ) * v l := by
  rw [dualPoly, finset_sum_coeff, Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
  · simp [coeff_X_pow]
  · intro i _ hi
    have h : l.val ≠ i.val := fun e => hi (Fin.ext e.symm)
    simp [coeff_X_pow,h]

theorem dualPoly_degree (d : ℕ) (v : Fin a → ℂ) :
    (dualPoly d v).natDegree ≤ a-1 := by
  apply natDegree_sum_le_of_forall_le
  intro l _
  rw [smul_eq_C_mul]
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  omega

theorem dualPoly_jet (z : ι → ℂ) (hr : r ≤ d) (v : Fin a → ℂ) (i : ι) (j : Fin r) :
    jet (z i) j.val (dualPoly d v) =
      (d.choose j.val : ℂ) * ((hermiteB d a r z)ᵀ.mulVec v) (i,j) := by
  rw [dualPoly, map_sum]
  change _ = _ * ∑ l : Fin a, hermiteB d a r z l (i,j) * v l
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul,smul_eq_mul,jet_power,hermiteB,of_apply]
  have hn := choose_ne (j.isLt.le.trans hr)
  dsimp
  field_simp
  ring

end
end FQHEResearch.JainA10Separation

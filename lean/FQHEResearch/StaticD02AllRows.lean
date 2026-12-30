import FQHEResearch.StaticD02Read

/-! B.3 for arbitrary physical spinor rows, even outside the injective range. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

open Polynomial

theorem arbitrary_input (p : ℕ) (f g : Label m → ℂ[X]) (T : Exterior m (q+1))
    (s : Sample (q+1)) :
    wave _ _ (table _ _ _ (parent p m q (transform (rowMatrix f g) (q+1) T))) s =
      chargedB01PowerSphereInput p m f g T.val (radius s) (phase s) := by
  rw [parent_wave, ContinuousMap.mul_apply, ContinuousMap.pow_apply, delta_apply,
    mul_comm, transformed_wave]
  simp_rw [row_sum]
  rfl

theorem arbitrary_projection (p : ℕ) (f g : Label m → ℂ[X])
    (hfg : ∀ r, chargedB01SpinorBounds m (f r) (g r)) (T : Exterior m (q+1)) :
    scaled p m q (projected p m q (transform (rowMatrix f g) (q+1) T)) =
      chargedQPProjectOnList
        (fun r => chargedB01SpinorA ((p*q:ℕ):ℂ) (m:ℂ) (f r) (g r))
        (fun r => chargedB01SpinorB (f r) (g r)) (fun _ => 0) T.val
        (List.finRange (q+1)) ((chargedVandermonde : Poly (q+1))^p) := by
  rw [← chargedB01PowerIntegralEq4 p m f g hfg T.val]
  unfold scaled read
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [overlap_integrated p _ _ (arbitrary_input p f g T)]
  rfl

theorem canonical_bounds (a : Label m) :
    chargedB01SpinorBounds m (chargedBasisF a) (chargedBasisG a) := by
  unfold chargedB01SpinorBounds chargedBasisF chargedBasisG
  split_ifs <;> constructor <;> apply (chargedQP_degree_iff_coeff (m+1) _).1 <;>
    simp only [natDegree_X_pow, natDegree_zero] <;> omega

theorem canonical_mode (s : Axis × Axis) (a : Label m) :
    ∑ b, rowMatrix chargedBasisF chargedBasisG b a * mode s b = mode s a := by
  obtain ⟨i,k⟩ := a
  fin_cases i <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, rowMatrix, chargedBasisF, chargedBasisG,
      coeff_X_pow, Fin.val_inj]

theorem canonical_transform (T : Exterior m n) :
    transform (rowMatrix chargedBasisF chargedBasisG) n T = T := by
  apply Subtype.ext
  apply wave_injective n m
  ext s
  rw [transformed_wave, wave_apply]
  simp_rw [canonical_mode]

end
end FQHEResearch.StaticD02

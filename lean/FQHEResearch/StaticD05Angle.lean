import FQHEResearch.StaticD05Contraction
import FQHEResearch.StaticD05Directions

/-! Damp each transverse coordinate by 1/4. For different cuts the
product has squared Hilbert-Schmidt norm at most 1/2. -/

namespace FQHEResearch.StaticD05.Four
noncomputable section

def scaled (t : Fin 7) (i j : Fin 4) : ℤ := (if i = j then 4 else 0) + numerator t i j

def rowSq (t u : Fin 7) (i j : Fin 4) : ℤ :=
  dot4 (scaled t i) (scaled u j)

def sum4 (f : Fin 4 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3

theorem sum4_cast (f : Fin 4 → ℤ) : (sum4 f : ℝ) = ∑ i, (f i : ℝ) := by
  simp [sum4,Fin.sum_univ_succ,add_assoc]

def tally (t u : Fin 7) := sum4 fun j => sum4 fun i => rowSq t u i j ^ 2

set_option maxHeartbeats 800000 in
theorem tally_bound : ∀ t u, t ≠ u → tally t u ≤ 32768 := by decide

theorem scaled_damp (t : Fin 7) (i j : Fin 4) :
    (scaled t i j : ℝ) = 16 * damp t (1/4) i j := by
  unfold scaled damp along
  split_ifs <;> push_cast <;> ring

theorem rowSq_cast (t u : Fin 7) (i j : Fin 4) :
    (rowSq t u i j : ℝ) = 256 * compose (damp t (1/4)) (damp u (1/4)) i j := by
  rw [rowSq,dot4_cast,compose,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [scaled_damp,scaled_damp,damp_symm u _ j k]
  ring

theorem angle_bound {t u : Fin 7} (h : t ≠ u) :
    square (compose (damp t (1/4)) (damp u (1/4))) ≤ 1/2 := by
  have ht : (tally t u : ℝ) ≤ 32768 := by exact_mod_cast tally_bound t u h
  simp only [tally,sum4_cast,Int.cast_pow,rowSq_cast,mul_pow,← Finset.mul_sum] at ht
  unfold square
  linarith only [ht]

theorem damped_overlap {t u : Fin 7} (h : t ≠ u) (d : ℕ) (f g : StaticD03.Plane.P 4) :
    ‖@inner ℂ _ _ (tensor d (rotate (damp t (1/4)) f))
      (tensor d (rotate (damp u (1/4)) g))‖^2 ≤
      (1/2 : ℝ)^d * ‖tensor d f‖^2 * ‖tensor d g‖^2 := by
  apply (overlap_sq (damp_symm u _) d f g).trans
  gcongr
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact angle_bound h

end
end FQHEResearch.StaticD05.Four

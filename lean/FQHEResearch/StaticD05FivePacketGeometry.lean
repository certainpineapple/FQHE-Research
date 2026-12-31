import FQHEResearch.StaticD04Euler
import FQHEResearch.StaticD05FivePacketInteger
import FQHEResearch.StaticD05FivePacketCard

/-! Exact real geometry of labelled 3+2 partitions of five particles. -/
namespace FQHEResearch.StaticD05
open StaticD04
noncomputable section

def fiveAxis (A : Finset (Fin 5)) : StaticD04.Axis 5 :=
  fun i => (rawFiveAxis A i : ℝ) / Real.sqrt 30

theorem five_axis_dot (A B : Finset (Fin 5)) :
    dot (fiveAxis A) (fiveAxis B) =
      ((∑ i, rawFiveAxis A i * rawFiveAxis B i : ℤ) : ℝ) / 30 := by
  unfold dot fiveAxis
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 30)]

theorem five_axis_unit {A : Finset (Fin 5)} (hA : A.card = 3) :
    dot (fiveAxis A) (fiveAxis A) = 1 := by
  rw [five_axis_dot,raw_five_unit A hA]
  norm_num

theorem five_axis_overlap {A B : Finset (Fin 5)} (hA : A.card = 3)
    (hB : B.card = 3) (h : A ≠ B) :
    |dot (fiveAxis A) (fiveAxis B)| ≤ (2:ℝ)/3 := by
  obtain ⟨hl,hu⟩ := raw_five_overlap A B hA hB h
  have h₁ : (-20:ℝ) ≤ ((∑ i, rawFiveAxis A i * rawFiveAxis B i : ℤ) : ℝ) := by
    exact_mod_cast hl
  have h₂ : ((∑ i, rawFiveAxis A i * rawFiveAxis B i : ℤ) : ℝ) ≤ 20 := by
    exact_mod_cast hu
  rw [five_axis_dot,abs_le]
  constructor <;> linarith

theorem five_axis_balance {A : Finset (Fin 5)} (hA : A.card = 3) :
    (∑ i, fiveAxis A i) = 0 := by
  unfold fiveAxis
  rw [← Finset.sum_div, ← Int.cast_sum, raw_five_balance A hA, Int.cast_zero, zero_div]

theorem five_axis_cross {A : Finset (Fin 5)} {i j : Fin 5}
    (hi : i ∈ A) (hj : j ∉ A) :
    ((fiveAxis A i - fiveAxis A j) / Real.sqrt 2)^2 = (5:ℝ)/12 := by
  simp only [fiveAxis,rawFiveAxis,if_pos hi,if_neg hj,Int.cast_ofNat,Int.cast_neg]
  rw [show (2:ℝ) / Real.sqrt 30 - (-3) / Real.sqrt 30 = 5 / Real.sqrt 30 by ring,
    div_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 30),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

end
end FQHEResearch.StaticD05

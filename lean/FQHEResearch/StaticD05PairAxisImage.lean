import FQHEResearch.StaticD04PairChart
import FQHEResearch.StaticD04PurePowerNorm
import FQHEResearch.StaticD05FivePacketGeometry

/-! Exact rotated separation axis and the two binomial probabilities
for a crossing pair of a 3+2 partition. -/
namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
open scoped StaticD04
noncomputable section

variable {s : ℕ}

def pairAxisImage (i j : Fin s) (v : Axis s) : Axis s :=
  fun r => ∑ k, v k * pairFrame i j k r

def pairAxisTransverse (i j : Fin s) (v : Axis s) : Axis s :=
  Function.update (pairAxisImage i j v) j 0

theorem pair_chart_linear (i j : Fin s) (v : Axis s) :
    pairChart i j (linear v) = linear (pairAxisImage i j v) := by
  simp only [pairChart,linear,pairAxisImage,map_sum,map_mul,orthRotate_C,orthRotate_X,
    Finset.mul_sum,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

theorem pair_axis_image_rel {i j : Fin s} (hne : i ≠ j) (v : Axis s) :
    pairAxisImage i j v j = pairRoot*(v j-v i) := by
  have h (k : Fin s) : pairFrame i j k j =
      (if k=i then -pairRoot else 0) + (if k=j then pairRoot else 0) := by
    by_cases hi : k=i <;> by_cases hj : k=j <;>
      simp_all [pairFrame,pairUnit,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,eq_comm]
  simp only [pairAxisImage,h,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

theorem pair_axis_transverse_zero (i j : Fin s) (v : Axis s) :
    pairAxisTransverse i j v j = 0 := by simp [pairAxisTransverse]

theorem pair_linear_split (i j : Fin s) (v : Axis s) :
    linear (pairAxisImage i j v) = C (pairAxisImage i j v j:ℂ)*X j +
      linear (pairAxisTransverse i j v) := by
  have h (k : Fin s) : pairAxisImage i j v k =
      (if k=j then pairAxisImage i j v j else 0) + pairAxisTransverse i j v k := by
    by_cases he : k=j
    · subst k; simp [pairAxisTransverse]
    · simp [pairAxisTransverse,he]
  have he : linear (pairAxisImage i j v) =
      ∑ k : Fin s, C (((if k=j then pairAxisImage i j v j else 0) + pairAxisTransverse i j v k : ℝ) : ℂ) * X k := by
    unfold linear
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h k]
  rw [he]
  simp only [Complex.ofReal_add,map_add,add_mul,Finset.sum_add_distrib]
  simp [apply_ite,ite_mul,linear]

theorem pair_axis_image_dot {i j : Fin s} (hne : i ≠ j) (v : Axis s) :
    dot (pairAxisImage i j v) (pairAxisImage i j v) = dot v v := by
  have h := fischer_norm_orthRotate (pairFrame i j) (pair_frame_orthonormal hne) (linear v)
  change ‖pairChart i j (linear v)‖ = ‖linear v‖ at h
  rw [pair_chart_linear] at h
  have h₁ := pure_power_norm_sq (pairAxisImage i j v) 1
  have h₂ := pure_power_norm_sq v 1
  simp only [pow_one,Nat.factorial_one,Nat.cast_one,one_mul] at h₁ h₂
  exact h₁.symm.trans ((congrArg (fun x : ℝ => x^2) h).trans h₂)

theorem pair_axis_transverse_dot (i j : Fin s) (v : Axis s) :
    dot (pairAxisImage i j v) (pairAxisImage i j v) =
      (pairAxisImage i j v j)^2 + dot (pairAxisTransverse i j v) (pairAxisTransverse i j v) := by
  have hh (k : Fin s) :
      pairAxisImage i j v k * pairAxisImage i j v k =
        (if k=j then (pairAxisImage i j v j)^2 else 0) +
          pairAxisTransverse i j v k * pairAxisTransverse i j v k := by
    by_cases h : k=j
    · subst k; simp [pairAxisTransverse,pow_two]
    · simp [pairAxisTransverse,h]
  conv_lhs => simp only [dot,hh,Finset.sum_add_distrib]
  simp [dot]

end
end FQHEResearch.StaticD04

namespace FQHEResearch.StaticD05
open StaticD04
noncomputable section

theorem five_cross_slot_sigma {A : Finset (Fin 5)} {i j : Fin 5}
    (hne : i ≠ j) (hi : i ∈ A) (hj : j ∉ A) :
    (pairAxisImage i j (fiveAxis A) j)^2 = (5:ℝ)/12 := by
  rw [pair_axis_image_rel hne]
  have h : pairRoot*(fiveAxis A j-fiveAxis A i) =
      -((fiveAxis A i-fiveAxis A j)/Real.sqrt 2) := by
    unfold pairRoot
    rw [div_eq_mul_inv]
    ring
  rw [h,neg_sq]
  exact five_axis_cross hi hj

theorem five_cross_slot_transverse {A : Finset (Fin 5)} {i j : Fin 5}
    (hA : A.card = 3) (hne : i ≠ j) (hi : i ∈ A) (hj : j ∉ A) :
    dot (pairAxisTransverse i j (fiveAxis A)) (pairAxisTransverse i j (fiveAxis A)) =
      (7:ℝ)/12 := by
  have h := pair_axis_transverse_dot i j (fiveAxis A)
  rw [pair_axis_image_dot hne,five_axis_unit hA,five_cross_slot_sigma hne hi hj] at h
  linarith

theorem five_cross_slot_sigma_any {A : Finset (Fin 5)} {i j : Fin 5}
    (hne : i ≠ j) (hcross : ¬ (i ∈ A ↔ j ∈ A)) :
    (pairAxisImage i j (fiveAxis A) j)^2 = (5:ℝ)/12 := by
  by_cases hi : i ∈ A
  · have hj : j ∉ A := fun hj => hcross (iff_of_true hi hj)
    exact five_cross_slot_sigma hne hi hj
  · have hj : j ∈ A := by
      by_contra hn
      exact hcross (iff_of_false hi hn)
    rw [pair_axis_image_rel hne]
    have he : pairRoot*(fiveAxis A j-fiveAxis A i) =
        (fiveAxis A j-fiveAxis A i)/Real.sqrt 2 := by
      unfold pairRoot
      rw [div_eq_mul_inv]
      ring
    rw [he]
    exact five_axis_cross hj hi

theorem five_cross_slot_transverse_any {A : Finset (Fin 5)} {i j : Fin 5}
    (hA : A.card = 3) (hne : i ≠ j) (hcross : ¬ (i ∈ A ↔ j ∈ A)) :
    dot (pairAxisTransverse i j (fiveAxis A)) (pairAxisTransverse i j (fiveAxis A)) =
      (7:ℝ)/12 := by
  have h := pair_axis_transverse_dot i j (fiveAxis A)
  rw [pair_axis_image_dot hne,five_axis_unit hA,five_cross_slot_sigma_any hne hcross] at h
  linarith

end
end FQHEResearch.StaticD05

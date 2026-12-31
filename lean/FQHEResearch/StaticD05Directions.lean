import FQHEResearch.StaticD05Rotate

/-! Use integer coordinates for the seven separation lines. The
projector onto a line has denominator twelve, including at matchings. -/

namespace FQHEResearch.StaticD05.Four
noncomputable section

def axis (t : Fin 7) (i : Fin 4) : ℤ :=
  if side t i then (if t.val < 4 then 3 else 1) else -1

def numerator (t : Fin 7) (i j : Fin 4) : ℤ :=
  (if t.val < 4 then 1 else 3) * axis t i * axis t j

def along (t : Fin 7) : Change := fun i j => (numerator t i j : ℝ) / 12

def damp (t : Fin 7) (a : ℝ) : Change :=
  fun i j => (if i = j then a else 0) + (1-a)*along t i j

theorem along_symm (t : Fin 7) (i j) : along t i j = along t j i := by
  unfold along numerator
  rw [mul_right_comm]

theorem damp_symm (t : Fin 7) (a : ℝ) (i j) : damp t a i j = damp t a j i := by
  unfold damp
  rw [along_symm t i j]
  by_cases he : i = j
  · simp [he]
  · simp [he,Ne.symm he]

def dot4 (x y : Fin 4 → ℤ) : ℤ := x 0*y 0 + x 1*y 1 + x 2*y 2 + x 3*y 3

theorem dot4_cast (x y : Fin 4 → ℤ) :
    (dot4 x y : ℝ) = ∑ i, (x i : ℝ) * y i := by
  simp [dot4,Fin.sum_univ_succ,add_assoc]

theorem idempotent_num : ∀ t i j,
    dot4 (numerator t i) (numerator t j) = 12 * numerator t i j := by decide

theorem along_sq (t : Fin 7) : compose (along t) (along t) = along t := by
  funext i j
  have h := congrArg (Int.cast (R := ℝ)) (idempotent_num t i j)
  rw [dot4_cast,Int.cast_mul,Int.cast_ofNat] at h
  unfold compose
  conv_lhs => arg 2; ext k; rw [along_symm t k j]
  unfold along
  simp_rw [div_mul_div_comm,← Finset.sum_div,h]
  ring

theorem damp_comp (t : Fin 7) (a b : ℝ) :
    compose (damp t a) (damp t b) = damp t (a*b) := by
  funext i j
  have h : ∑ k, along t i k * along t k j = along t i j :=
    congrFun (congrFun (along_sq t) i) j
  unfold compose damp
  simp only [add_mul,mul_add,Finset.sum_add_distrib,ite_mul,mul_ite,zero_mul,mul_zero]
  simp only [Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp_rw [mul_mul_mul_comm (1-a) _ (1-b) _,← Finset.mul_sum,h]
  split_ifs <;> ring

theorem internal_scale {t : Fin 7} {e : Fin 6} (he : Inside t e) :
    along t (ends e).1 = along t (ends e).2 := by
  funext i
  unfold along numerator axis
  rw [show side t (ends e).1 = side t (ends e).2 from he]

end
end FQHEResearch.StaticD05.Four

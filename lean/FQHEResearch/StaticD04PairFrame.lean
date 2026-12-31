import FQHEResearch.StaticD04OrthonormalRotate

/-! Explicit orthonormal two-coordinate chart on arbitrary labelled
guiding variables. The centre is slot i and the relative coordinate
is slot j. -/
namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
noncomputable section

variable {s : ℕ}

def pairUnit (k : Fin s) : Axis s := fun r => if r = k then 1 else 0

def pairRoot : ℝ := (Real.sqrt 2)⁻¹

theorem pair_root_sq : pairRoot^2 = 1/2 := by
  rw [pairRoot,inv_pow,Real.sq_sqrt (by norm_num),one_div]

private theorem dot_add_l (u v w : Axis s) :
    dot (u+v) w = dot u w + dot v w := by
  simp [dot,Pi.add_apply,add_mul,Finset.sum_add_distrib]

private theorem dot_sub_l (u v w : Axis s) :
    dot (u-v) w = dot u w - dot v w := by
  simp [dot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

private theorem dot_scale_l (c : ℝ) (u v : Axis s) :
    dot (c • u) v = c * dot u v := by
  simp [dot,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

private theorem dot_commute (u v : Axis s) : dot u v = dot v u := by
  unfold dot
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem dot_add_r (u v w : Axis s) :
    dot u (v+w) = dot u v + dot u w := by
  simp [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]

private theorem dot_sub_r (u v w : Axis s) :
    dot u (v-w) = dot u v - dot u w := by
  simp [dot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

private theorem dot_scale_r (c : ℝ) (u v : Axis s) :
    dot u (c • v) = c * dot u v := by
  rw [dot_commute u _,dot_scale_l,dot_commute v u]

private theorem dot_pairUnit_l (k : Fin s) (v : Axis s) :
    dot (pairUnit k) v = v k := by
  simp [dot,pairUnit,ite_mul]

private theorem dot_pairUnit_r (k : Fin s) (v : Axis s) :
    dot v (pairUnit k) = v k := by
  rw [dot_commute,dot_pairUnit_l]

def pairFrame (i j k : Fin s) : Axis s :=
  if k=i then pairRoot • (pairUnit i-pairUnit j)
  else if k=j then pairRoot • (pairUnit i+pairUnit j)
  else pairUnit k

def pairFrameInv (i j k : Fin s) : Axis s :=
  if k=i then pairRoot • (pairUnit i+pairUnit j)
  else if k=j then pairRoot • (pairUnit j-pairUnit i)
  else pairUnit k

theorem pair_frame_orthonormal {i j : Fin s} (hne : i ≠ j) :
    ∀ k l : Fin s, dot (pairFrame i j k) (pairFrame i j l) =
      if k=l then 1 else 0 := by
  intro k l
  by_cases hki : k=i
  · subst k
    by_cases hli : l=i
    · subst l
      simp [pairFrame,dot_scale_l,dot_scale_r,dot_sub_l,dot_sub_r,
        dot_pairUnit_l,pairUnit,hne,hne.symm] <;> nlinarith [pair_root_sq]
    · by_cases hlj : l=j
      · subst l
        simp [pairFrame,hne,hne.symm,dot_scale_l,dot_scale_r,
          dot_sub_l,dot_add_r,dot_pairUnit_l,pairUnit] <;> ring
      · simp [pairFrame,hli,hlj,hne,dot_scale_l,dot_sub_l,dot_pairUnit_r,
          pairUnit,Ne.symm hli,Ne.symm hlj]
  · by_cases hkj : k=j
    · subst k
      by_cases hli : l=i
      · subst l
        simp [pairFrame,hne,hne.symm,dot_scale_l,dot_scale_r,
          dot_add_l,dot_sub_r,dot_pairUnit_l,pairUnit] <;> ring
      · by_cases hlj : l=j
        · subst l
          simp [pairFrame,hne,hne.symm,dot_scale_l,dot_scale_r,
            dot_add_l,dot_add_r,dot_pairUnit_l,pairUnit] <;> nlinarith [pair_root_sq]
        · simp [pairFrame,hli,hlj,hne,hne.symm,dot_scale_l,dot_add_l,dot_pairUnit_r,
            pairUnit,Ne.symm hli,Ne.symm hlj]
    · by_cases hli : l=i
      · subst l
        simp [pairFrame,hki,hkj,hne,dot_scale_r,dot_sub_r,dot_pairUnit_l,
          pairUnit,Ne.symm hki,Ne.symm hkj]
      · by_cases hlj : l=j
        · subst l
          simp [pairFrame,hki,hkj,hne,hne.symm,dot_scale_r,dot_add_r,dot_pairUnit_l,
            pairUnit,Ne.symm hki,Ne.symm hkj]
        · simp [pairFrame,hki,hkj,hli,hlj,dot_pairUnit_l,pairUnit,eq_comm]

end
end FQHEResearch.StaticD04

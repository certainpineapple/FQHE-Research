import FQHEResearch.StaticD04PairFrame

/-! Inverse chart substitutions for the concrete pair frame. -/
namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
noncomputable section

variable {s : ℕ}

private theorem linear_pairUnit (k : Fin s) : linear (pairUnit k) = X k := by
  simp [linear,pairUnit,apply_ite,ite_mul]

private theorem linear_add_axis (u v : Axis s) : linear (u+v) = linear u+linear v := by
  simp only [linear,Pi.add_apply,Complex.ofReal_add,map_add,add_mul,Finset.sum_add_distrib]

private theorem linear_sub_axis (u v : Axis s) : linear (u-v) = linear u-linear v := by
  simp only [linear,Pi.sub_apply,Complex.ofReal_sub,map_sub,sub_mul,Finset.sum_sub_distrib]

private theorem linear_scale_axis (c : ℝ) (u : Axis s) :
    linear (c • u) = C (c:ℂ)*linear u := by
  simp only [linear,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,map_mul,
    Finset.mul_sum,mul_assoc]

def pairChart (i j : Fin s) : P s →+* P s := orthRotate (pairFrame i j)

def pairChartInv (i j : Fin s) : P s →+* P s := orthRotate (pairFrameInv i j)

theorem pair_chart_Xi (i j : Fin s) :
    pairChart i j (X i) = C (pairRoot:ℂ)*(X i-X j) := by
  simp [pairChart,pairFrame,linear_scale_axis,linear_sub_axis,linear_pairUnit]

theorem pair_chart_Xj {i j : Fin s} (hne : i ≠ j) :
    pairChart i j (X j) = C (pairRoot:ℂ)*(X i+X j) := by
  simp [pairChart,pairFrame,hne.symm,linear_scale_axis,linear_add_axis,linear_pairUnit,mul_add]

private theorem pair_chart_other {i j k : Fin s} (hi : k ≠ i) (hj : k ≠ j) :
    pairChart i j (X k) = X k := by
  simp [pairChart,pairFrame,hi,hj,linear_pairUnit]

theorem pair_chart_inv_Xi (i j : Fin s) :
    pairChartInv i j (X i) = C (pairRoot:ℂ)*(X i+X j) := by
  simp [pairChartInv,pairFrameInv,linear_scale_axis,linear_add_axis,linear_pairUnit,mul_add]

theorem pair_chart_inv_Xj {i j : Fin s} (hne : i ≠ j) :
    pairChartInv i j (X j) = C (pairRoot:ℂ)*(X j-X i) := by
  simp [pairChartInv,pairFrameInv,hne.symm,linear_scale_axis,linear_sub_axis,linear_pairUnit]

private theorem pair_chart_inv_other {i j k : Fin s} (hi : k ≠ i) (hj : k ≠ j) :
    pairChartInv i j (X k) = X k := by
  simp [pairChartInv,pairFrameInv,hi,hj,linear_pairUnit]

private theorem pair_chart_twice_root :
    (2 : P s)*C (pairRoot:ℂ)^2 = 1 := by
  have h : (2:ℂ)*(pairRoot:ℂ)^2 = 1 := by
    rw [← Complex.ofReal_pow,pair_root_sq]
    norm_num
  simpa only [map_mul,map_pow,map_ofNat,map_one] using congrArg (C : ℂ →+* P s) h

theorem pair_chart_left_inverse {i j : Fin s} (hne : i ≠ j) (f : P s) :
    pairChartInv i j (pairChart i j f) = f := by
  have he : (pairChartInv i j).comp (pairChart i j) = RingHom.id (P s) := by
    apply ringHom_ext
    · intro c; simp [pairChart,pairChartInv]
    · intro k
      change pairChartInv i j (pairChart i j (X k)) = X k
      by_cases hki : k=i
      · subst k
        rw [pair_chart_Xi,map_mul,map_sub,pair_chart_inv_Xi,pair_chart_inv_Xj hne]
        have hc : pairChartInv i j (C (pairRoot:ℂ)) = C (pairRoot:ℂ) := orthRotate_C _ _
        rw [hc]
        linear_combination (X i : P s) * (pair_chart_twice_root (s := s))
      · by_cases hkj : k=j
        · subst k
          rw [pair_chart_Xj hne,map_mul,map_add,pair_chart_inv_Xi,pair_chart_inv_Xj hne]
          have hc : pairChartInv i j (C (pairRoot:ℂ)) = C (pairRoot:ℂ) := orthRotate_C _ _
          rw [hc]
          linear_combination (X j : P s) * (pair_chart_twice_root (s := s))
        · rw [pair_chart_other hki hkj,pair_chart_inv_other hki hkj]
  exact DFunLike.congr_fun he f

theorem pair_chart_right_inverse {i j : Fin s} (hne : i ≠ j) (f : P s) :
    pairChart i j (pairChartInv i j f) = f := by
  have he : (pairChart i j).comp (pairChartInv i j) = RingHom.id (P s) := by
    apply ringHom_ext
    · intro c; simp [pairChart,pairChartInv]
    · intro k
      change pairChart i j (pairChartInv i j (X k)) = X k
      by_cases hki : k=i
      · subst k
        rw [pair_chart_inv_Xi,map_mul,map_add,pair_chart_Xi,pair_chart_Xj hne]
        have hc : pairChart i j (C (pairRoot:ℂ)) = C (pairRoot:ℂ) := orthRotate_C _ _
        rw [hc]
        linear_combination (X i : P s) * (pair_chart_twice_root (s := s))
      · by_cases hkj : k=j
        · subst k
          rw [pair_chart_inv_Xj hne,map_mul,map_sub,pair_chart_Xj hne,pair_chart_Xi]
          have hc : pairChart i j (C (pairRoot:ℂ)) = C (pairRoot:ℂ) := orthRotate_C _ _
          rw [hc]
          linear_combination (X j : P s) * (pair_chart_twice_root (s := s))
        · rw [pair_chart_inv_other hki hkj,pair_chart_other hki hkj]
  exact DFunLike.congr_fun he f

end
end FQHEResearch.StaticD04

import FQHEResearch.StaticD05PairCenterChart

/-! Exact centre derivative identity in the repeated-centre chart.
The relative slot set to zero is different from its centre slot. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {s : ℕ}

def pairCommon (i j : Fin s) : P s →ₗ[ℂ] P s :=
  (pderiv i).toLinearMap + (pderiv j).toLinearMap

theorem pair_common_apply (i j : Fin s) (f : P s) :
    pairCommon i j f = pderiv i f+pderiv j f := rfl

private theorem pair_common_mul (i j : Fin s) (f g : P s) :
    pairCommon i j (f*g) = pairCommon i j f*g + f*pairCommon i j g := by
  simp only [pair_common_apply,pderiv_mul]
  ring

private theorem pair_chart_common_X {i j : Fin s} (hne : i ≠ j) (k : Fin s) :
    pderiv i (pairChart i j (X k)) = C (pairRoot:ℂ)*pairChart i j (pairCommon i j (X k)) := by
  by_cases hi : k=i
  · subst k
    rw [pair_chart_Xi,pderiv_C_mul,map_sub]
    simp [pair_common_apply,pderiv_X,Pi.single_apply,hne,hne.symm]
  · by_cases hj : k=j
    · subst k
      rw [pair_chart_Xj hne,pderiv_C_mul,map_add]
      simp [pair_common_apply,pderiv_X,Pi.single_apply,hne,hne.symm]
    · have hx : pairChart i j (X k) = X k := by
        simp [pairChart,pairFrame,hi,hj,linear,pairUnit,apply_ite,ite_mul]
      rw [hx]
      simp [pair_common_apply,pderiv_X,Pi.single_apply,hi,hj,Ne.symm hi,Ne.symm hj]

theorem pair_chart_common {i j : Fin s} (hne : i ≠ j) (f : P s) :
    pderiv i (pairChart i j f) = C (pairRoot:ℂ)*pairChart i j (pairCommon i j f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pairChart,pair_common_apply]
  | add f g hf hg => simp only [map_add,hf,hg,mul_add]
  | mul_X f k hf =>
    rw [map_mul,pderiv_mul,hf,pair_chart_common_X hne,
      pair_common_mul,map_add,map_mul,map_mul]
    ring

theorem zero_slot_derivative_ne {i j : Fin s} (hne : i ≠ j) (f : P s) :
    pderiv i (zeroSlot j f) = zeroSlot j (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f k hf =>
    rw [map_mul,pderiv_mul,hf,pderiv_mul,map_add,map_mul,map_mul]
    by_cases hk : k=j
    · subst k
      simp [pderiv_X,Pi.single_apply,hne,hne.symm]
    · simp [pderiv_X,Pi.single_apply,hk]

def pairCenterRead (i j : Fin s) (f : P s) : P s :=
  zeroSlot j (pairChart i j f)

theorem pair_center_read_common {i j : Fin s} (hne : i ≠ j) (f : P s) :
    pderiv i (pairCenterRead i j f) = C (pairRoot:ℂ)*pairCenterRead i j (pairCommon i j f) := by
  unfold pairCenterRead
  rw [zero_slot_derivative_ne hne,pair_chart_common hne,map_mul,zero_slot_C]

end
end FQHEResearch.StaticD05

import FQHEResearch.StaticD04AxisOccupied
import FQHEResearch.StaticD05ActualInternalRow

/-! Exact extraction commutation for the physical internal contact chart.
The proof uses vacuum uniqueness and actual ring homomorphisms. -/
namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section

variable {s : ℕ}

theorem axisVacuum_linear_zero (v : Axis s) (hv : dot v v=1) :
    axisVacuum v (linear v)=0 := by
  let g := axisVacuum v (linear v)
  have hg : lower v g=0 := axisVacuum_lower v hv _
  have h := axisVacuum_inner_left v (linear v) hg
  have he := inner_linear v (1 : P s) g
  rw [mul_one,hg,inner_zero_right] at he
  exact inner_self_eq_zero.mp (h.symm.trans he)

theorem axisVacuum_transport (v w : Axis s) (hv : dot v v=1) (hw : dot w w=1)
    (R : P s →+* P s) (hlin : R (linear v)=linear w)
    (hlow : ∀ f : P s, lower w (R f)=R (lower v f)) (f : P s) :
    axisVacuum w (R f)=R (axisVacuum v f) := by
  have hfix : lower w (R (axisVacuum v f))=0 := by
    rw [hlow,axisVacuum_lower v hv,map_zero]
  obtain ⟨g,hg⟩ := axisVacuum_diff v f
  have h := congrArg (fun z : P s => axisVacuum w (R z)) hg
  simp only [map_sub,map_mul,hlin,axisVacuum_linear_zero w hw,zero_mul,
    axisVacuum_of_lower_zero w hw hfix] at h
  exact sub_eq_zero.mp h

theorem axisOccupiedProject_transport (v w : Axis s) (hv : dot v v=1)
    (hw : dot w w=1) (R : P s →+* P s) (hlin : R (linear v)=linear w)
    (hC : ∀ c : ℂ, R (C c)=C c)
    (hlow : ∀ f : P s, lower w (R f)=R (lower v f)) (n : ℕ) (f : P s) :
    axisOccupiedProject w n (R f)=R (axisOccupiedProject v n f) := by
  have hfall (k : ℕ) : ∀ f : P s, fall w k (R f)=R (fall v k f) := by
    induction k with
    | zero => intro f; simp [fall]
    | succ k hk => intro f; rw [fall_succ,fall_succ,hk,hlow]
  unfold axisOccupiedProject axisOccupiedTail
  rw [← C_mul',← C_mul',map_mul,map_mul,map_pow,hlin,hC,hfall,
    axisVacuum_transport v w hv hw R hlin hlow]

end
end FQHEResearch.StaticD04

namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {s : ℕ}

theorem occupied_internal_center_read {i j : Fin s} (hne : i ≠ j)
    {v : Axis s} (hu : dot v v=1) (hv : v i=v j) (n : ℕ) (f : P s) :
    axisOccupiedProject (pairAxisImage i j v) n (pairCenterRead i j f)=
      pairCenterRead i j (axisOccupiedProject v n f) := by
  let R := (zeroSlot j).comp (pairChart i j)
  have hz : pairAxisImage i j v j=0 := by
    rw [pair_axis_image_rel hne,hv,sub_self,mul_zero]
  have hlin : R (linear v)=linear (pairAxisImage i j v) := by
    change zeroSlot j (pairChart i j (linear v))=_
    rw [pair_chart_linear]
    unfold linear
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : k=j
    · subst k; simp [hz]
    · simp [h]
  have hC (c : ℂ) : R (C c)=C c := by
    change zeroSlot j (pairChart i j (C c))=C c
    rw [show pairChart i j (C c)=C c from orthRotate_C (pairFrame i j) c,zero_slot_C]
  exact axisOccupiedProject_transport v _ hu ((pair_axis_image_dot hne v).trans hu)
    R hlin hC (lower_internal_center_read hne hv) n f

end
end FQHEResearch.StaticD05

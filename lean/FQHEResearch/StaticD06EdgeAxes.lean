import FQHEResearch.StaticD06Matching
import FQHEResearch.StaticD05Readout

/-! Each directed edge defines a complete chart with the edge first.
The opposite chart has the same separation coordinate. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 StaticD05.Four MvPolynomial
noncomputable section

def axisIndex (e : Edge) : I := if e.val < 3 then 1 else 2

def order (e : Edge) (j k : ℕ) : Degrees := if e.val < 3 then (j,k) else (k,j)

theorem order_left (t : I) (j k : ℕ) : order (left t) j k = (j,k) := by
  rw [order,if_pos (show (left t).val < 3 from t.isLt)]

theorem order_right (t : I) (j k : ℕ) : order (right t) j k = (k,j) := by
  rw [order,if_neg (by unfold right; dsimp; omega)]

theorem order_add (e : Edge) (j k : ℕ) : (order e j k).1 + (order e j k).2 = j+k := by
  unfold order
  split <;> simp [Nat.add_comm]

theorem edge_axis (e : Edge) (i : Fin 4) :
    axisAt (chart e) (axisIndex e) i =
      (if i = (ends e).2 then 1 else 0) - (if i = (ends e).1 then 1 else 0) :=
  (by decide +kernel : ∀ e i, axisAt (chart e) (axisIndex e) i =
    (if i = (ends e).2 then 1 else 0) - (if i = (ends e).1 then 1 else 0)) e i

theorem edge_create (e : Edge) : coord (chart e) (axisIndex e) = line e := by
  simp [coord,create,edge_axis,sub_mul,Finset.sum_sub_distrib,ite_mul,
    line,JainDifferencePrime.difference]

theorem edge_lower (e : Edge) (f : P 4) :
    lower (axisAt (chart e) (axisIndex e)) f = diff e f := by
  simp [lower,edge_axis,sub_mul,Finset.sum_sub_distrib,ite_mul,diff_apply]

theorem other_index : ∀ e, axisIndex e ≠ axisIndex (opposite e) := by decide

theorem chart_opposite : ∀ e, chart (opposite e) = chart e := by decide

theorem centered_coord (e : Edge) {l : I} (h : l ≠ axisIndex e) :
    center e (coord (chart e) l) = coord (chart e) l := by
  have hv : ∀ e l, l ≠ axisIndex e →
      axisAt (chart e) l (ends e).1 = axisAt (chart e) l (ends e).2 := by
    decide +kernel
  let a := axisAt (chart e) l
  have hs (i : Fin 4) : a (Four.flip e i) = a i := by
    by_cases hi : i = (ends e).1
    · rw [hi,Four.flip,Equiv.swap_apply_left]; exact (hv e l h).symm
    by_cases hj : i = (ends e).2
    · rw [hj,Four.flip,Equiv.swap_apply_right]; exact hv e l h
    rw [Four.flip,Equiv.swap_apply_of_ne_of_ne hi hj]
  have hr : (∑ i, C (a i : ℂ) * (X (Four.flip e i) : P 4)) = create a := by
    rw [← Equiv.sum_comp (Four.flip e)]
    simp only [hs,flip_twice,create]
  change center e (create a) = create a
  have hc (z : ℂ) : center e (C z) = C z := rotate_C _ _
  unfold create
  simp only [map_sum,map_mul,hc,center_X,mul_left_comm _ (C (1/2:ℂ)),
    ← Finset.mul_sum,mul_add,Finset.sum_add_distrib,hr]
  rw [← mul_add]
  change C (1/2 : ℂ) * (create a + create a) = create a
  rw [← two_mul,← mul_assoc,mul_comm _ 2, show (2 : P 4) * C (1/2:ℂ) = 1 from twice_half,one_mul]

end
end FQHEResearch.StaticD06

import FQHEResearch.PairedH03Layers

/-! Summing the actual four-denominator expression (R.6). -/
noncomputable section
namespace FQHEResearch.PairedH03
open Finset Shape

theorem branch_sum {χ m j R : ℕ} (hm : Large m R) (hj : j ≤ R) (b : Bool)
    (hb : b = true → χ = 0) :
    (∑ q ∈ (layers χ m j).filter (branch b), layerCount χ j q) = count b m j := by
  have he (q : Shape) (h : branch b q) :
      q.shift χ = neutral q.delta + q.rows*(q.rows+q.delta.natAbs) := by
    cases b with
    | false => exact shift_regular χ h
    | true => rw [hb rfl]; exact shift_paired h
  rw [← sum_boxes]
  refine sum_bij' (fun q _ => (q.delta,q.rows)) (fun x _ => chart b m x.1 x.2)
    ?_ ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hq,hbq⟩ := mem_filter.mp hq
    obtain ⟨hs,hc⟩ := mem_layers.mp hq
    rw [he q hbq] at hc
    exact mem_boxes.mpr ⟨(chart_inverse hs hbq).1,hc⟩
  · rintro ⟨d,r⟩ hx
    obtain ⟨hl,hc⟩ := mem_boxes.mp hx
    obtain ⟨hd,hr,hk⟩ := chart_data b m d r
    refine mem_filter.mpr ⟨mem_layers.mpr ⟨chart_size hm hl (hc.trans hj),?_⟩,hk⟩
    rw [he _ hk, hd,hr]
    exact hc
  · intro q hq
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hq
    exact (chart_inverse (mem_layers.mp h₁).1 h₂).2
  · rintro ⟨d,r⟩ _
    exact Prod.ext (chart_data b m d r).1 (chart_data b m d r).2.1
  · intro q hq
    exact layer_box hm hj (mem_filter.mp hq).1

theorem regular_layers {m j R : ℕ} (hm : Large m R) (hj : j ≤ R) :
    (∑ q ∈ layers 1 m j, layerCount 1 j q) = count false m j := by
  have h : (layers 1 m j).filter (branch false) = layers 1 m j := by
    apply filter_true_of_mem
    intro q hq
    obtain ⟨hs,hc⟩ := mem_layers.mp hq
    rcases remaining hm hs (hc.trans hj) with hr | ⟨hz,_⟩
    · exact hr.1
    · exact False.elim (by omega)
  rw [← h]
  exact branch_sum hm hj false (by simp)

theorem critical_layers {m j R : ℕ} (hm : Large m R) (hj : j ≤ R) :
    (∑ q ∈ layers 0 m j, layerCount 0 j q) = count false m j + count true m j := by
  have h : (layers 0 m j).filter (fun q => ¬branch false q) =
      (layers 0 m j).filter (branch true) := by
    apply filter_congr
    intro q hq
    obtain ⟨hs,hc⟩ := mem_layers.mp hq
    have ha := remaining hm hs (hc.trans hj)
    have hl := marked_small (l := q.l) (v := q.v) (R := R) (by
      unfold shift offset at hc
      omega)
    unfold Large at hm
    unfold size at hs
    change q.b ≠ 0 ↔ q.A = 0
    omega
  rw [← sum_filter_add_sum_filter_not _ (branch false), h,
    branch_sum hm hj false (by simp), branch_sum hm hj true (fun _ => rfl)]

def critical : ℂ := 2/3
def chi (t : ℂ) := if t = critical then 0 else 1

theorem low_layer_sum {m j R : ℕ} (hm : Large m R) (hj : j ≤ R) (t : ℂ) :
    (∑ q ∈ layers (chi t) m j, layerCount (chi t) j q) =
      count false m j + if t = critical then count true m j else 0 := by
  unfold chi
  split
  · exact critical_layers hm hj
  · rw [add_zero]; exact regular_layers hm hj

end FQHEResearch.PairedH03

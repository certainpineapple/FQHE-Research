import FQHEResearch.PairedH03Chart
import FQHEResearch.PairedH03Durfee

/-! The coefficient of a marked layer and the finite set of relevant layers. -/
noncomputable section
namespace FQHEResearch.PairedH03
open PowerSeries Finset

def layers (χ m j : ℕ) : Finset Shape :=
  let s := range (m+1)
  (((s ×ˢ s ×ˢ s ×ˢ s).image fun x =>
    Shape.mk x.1 x.2.1 x.2.2.1 x.2.2.2)).filter fun q => q.size = m ∧ q.shift χ ≤ j

@[simp] theorem mem_layers {χ m j : ℕ} {q : Shape} :
    q ∈ layers χ m j ↔ q.size = m ∧ q.shift χ ≤ j := by
  rw [layers, mem_filter]
  refine ⟨And.right,fun h => ⟨mem_image.mpr ⟨(q.A,q.l,q.b,q.v),?_,rfl⟩,h⟩⟩
  have hs := h.1
  unfold Shape.size at hs
  simp only [mem_product,mem_range]
  omega

def layerCount (χ j : ℕ) (q : Shape) :=
  coeff ℕ j (X^(q.shift χ) * (parts q.A * parts q.b * (parts q.l * parts q.v)))

def boxCount (j : ℕ) (d : ℤ) (r : ℕ) :=
  coeff ℕ j (X^(neutral d + r*(r+d.natAbs)) * (unrestricted * (parts r * parts (r+d.natAbs))))

theorem box_zero {j r : ℕ} {d : ℤ} (h : ¬neutral d + r*(r+d.natAbs) ≤ j) :
    boxCount j d r = 0 := by rw [boxCount,coeff_X_pow_mul',if_neg h]

theorem layer_box {χ m j R : ℕ} {q : Shape} (hm : Large m R) (hj : j ≤ R)
    (hq : q ∈ layers χ m j) :
    layerCount χ j q = boxCount j q.delta q.rows := by
  obtain ⟨hs,hc⟩ := mem_layers.mp hq
  have he : parts q.l * parts q.v = parts q.rows * parts (q.rows + q.delta.natAbs) := by
    unfold Shape.rows Shape.delta
    rcases le_total q.l q.v with h|h
    · rw [min_eq_left h, show q.l+((q.l:ℤ)-q.v).natAbs = q.v by omega]
    · rw [min_eq_right h, show q.v+((q.l:ℤ)-q.v).natAbs = q.l by omega,mul_comm]
  unfold layerCount boxCount
  rw [he, coeff_X_pow_mul',coeff_X_pow_mul']
  rcases Shape.remaining hm hs (hc.trans hj) with ⟨hb,hA⟩|⟨hχ,hA,hb⟩
  · rw [Shape.shift_regular χ (show Shape.branch false q from hb), hb, show parts 0 = 1 from rfl,
      mul_one, parts_mul_eq _ (le_trans (Nat.sub_le j _) (hj.trans hA))]
  · subst χ
    rw [Shape.shift_paired (show Shape.branch true q from hA), hA, show parts 0 = 1 from rfl,
      one_mul, parts_mul_eq _ (le_trans (Nat.sub_le j _) (hj.trans hb.le))]

def boxes (b : Bool) (m j : ℕ) :=
  ((charges b m j) ×ˢ range (j+1)).filter fun x =>
    neutral x.1 + x.2*(x.2+x.1.natAbs) ≤ j

@[simp] theorem mem_boxes {b : Bool} {m j : ℕ} {x : ℤ × ℕ} :
    x ∈ boxes b m j ↔ lattice b m x.1 ∧ neutral x.1 + x.2*(x.2+x.1.natAbs) ≤ j := by
  simp only [boxes,mem_filter,mem_product,mem_charges,mem_range]
  have he : x.2 ≤ x.2*(x.2+x.1.natAbs) := by
    by_cases hx : x.2 = 0
    · simp [hx]
    exact Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨fun h => ⟨h.1.1.1,h.2⟩, fun h => ⟨⟨⟨h.1,by omega⟩,by omega⟩,h.2⟩⟩

theorem sum_boxes (b : Bool) (m j : ℕ) :
    (∑ x ∈ boxes b m j, boxCount j x.1 x.2) = count b m j := by
  rw [boxes,sum_filter,sum_product]
  apply sum_congr rfl
  intro d _
  rw [sector, ← rectangle_two (le_refl j) d.natAbs (neutral d)]
  apply sum_congr rfl
  intro r _
  split
  · rfl
  · exact (box_zero (j:=j) (d:=d) (r:=r) (by assumption)).symm

end FQHEResearch.PairedH03

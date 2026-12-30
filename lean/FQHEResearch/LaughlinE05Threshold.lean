import FQHEResearch.LaughlinE05Bounds

namespace FQHEResearch.LaughlinE05

def sectors (r ℓ : ℕ) : ℕ := (ℓ-1)/r + 1
def remainder (r ℓ : ℕ) : ℕ := ℓ-1-r*(sectors r ℓ-1)

def order (r ℓ : ℕ) : ℕ :=
  if r ≤ sectors r ℓ then r else
    sectors r ℓ + if sectors r ℓ ≤ remainder r ℓ then 1 else 0

variable {r ℓ a : ℕ}

theorem sectors_spec (hr : 2 ≤ r) (hl : 2 ≤ ℓ) :
    r * (sectors r ℓ - 1) < ℓ ∧ ℓ ≤ r * sectors r ℓ := by
  have h := Nat.mod_add_div (ℓ-1) r
  have h' := Nat.mod_lt (ℓ-1) (by omega : 0 < r)
  unfold sectors
  rw [Nat.add_sub_cancel, Nat.mul_succ]
  omega

theorem sectors_lt (hr : 2 ≤ r) (hl : 2 ≤ ℓ) : sectors r ℓ < ℓ := by
  have h := (sectors_spec hr hl).1
  have := Nat.mul_le_mul_right (sectors r ℓ-1) hr
  omega

def Separates (r ℓ a : ℕ) : Prop :=
  2 ≤ a ∧ a ≤ ℓ ∧ firstIndex r ℓ a < ℓ+1-a ∧
    firstIndex r ℓ a + a ≤ firstIndex r ℓ (a-1)

theorem separates_occupied (hr : 2 ≤ r) (hl : 2 ≤ ℓ) (ha : 2 ≤ a)
    (har : a ≤ r) (haq : a ≤ sectors r ℓ) : Separates r ℓ a := by
  have ht := sectors_lt hr hl
  have hs := (sectors_spec hr hl).1
  have hm := Nat.mul_le_mul_left r (Nat.sub_le_sub_right haq 1)
  have hp := Nat.mul_le_mul_right (a-1) hr
  have he : r * (a-1) = r * (a-1-1) + r := by
    rw [← Nat.mul_succ, show (a-1-1).succ = a-1 by omega]
  unfold Separates firstIndex
  omega

theorem separates_order (hr : 2 ≤ r) (hl : 2 ≤ ℓ) : Separates r ℓ (order r ℓ) := by
  have ht := sectors_lt hr hl
  obtain ⟨hs,hu⟩ := sectors_spec hr hl
  have hq : 1 ≤ sectors r ℓ := Nat.succ_pos _
  unfold order
  split
  · exact separates_occupied hr hl hr le_rfl (by assumption)
  split
  · unfold Separates firstIndex
    rw [Nat.add_sub_cancel]
    unfold remainder at *
    omega
  · have hq2 : 2 ≤ sectors r ℓ := by
      by_contra h
      have hz : sectors r ℓ-1 = 0 := by omega
      unfold remainder at *
      have hz' : r*(sectors r ℓ-1) = 0 := by rw [hz,mul_zero]
      omega
    exact separates_occupied hr hl hq2 (by omega) le_rfl

theorem order_large (hr : 2 ≤ r) (hl : 2 ≤ ℓ) (hw : r*(r-1) ≤ ℓ) :
    order r ℓ = r := by
  unfold order
  split
  · rfl
  have hu := (sectors_spec hr hl).2
  have he : sectors r ℓ = r-1 :=
    le_antisymm (by omega) (Nat.le_of_mul_le_mul_left (hw.trans hu) (by omega))
  have hb : r*(r-1) = r*(sectors r ℓ-1) + r := by
    rw [← Nat.mul_succ, show (sectors r ℓ-1).succ = r-1 by omega]
  unfold remainder
  split <;> omega

theorem above_order {R : Type*} [CommRing R] [Algebra ℚ R] {h g : ℕ → R}
    (h0 : h 0 = 1) (g0 : g 0 = 1) (hr : 2 ≤ r) (hl : 2 ≤ ℓ)
    (ha : order r ℓ < a) : tail g (firstIndex r ℓ a) ≤ lower h g r ℓ a := by
  by_cases har : r < a
  · exact le_sup_of_le_right (cap h0 (by omega) har)
  have hq : sectors r ℓ < r := by unfold order at ha; split at ha <;> omega
  rw [order, if_neg (not_le.mpr hq)] at ha
  by_cases hlarge : sectors r ℓ+2 ≤ a
  · have hs := (sectors_spec hr hl).2
    have hm := Nat.mul_le_mul_left r (show sectors r ℓ ≤ a-1-1 by omega)
    rw [after_empty h0 g0 (by omega) (by unfold firstIndex; omega)]
    exact le_top
  have hδ : remainder r ℓ < sectors r ℓ := by split at ha <;> omega
  have he : a = sectors r ℓ+1 := by split at ha <;> omega
  unfold remainder at hδ
  rw [he, small h0 g0 hq.le (by unfold firstIndex; omega)]
  exact le_top

end FQHEResearch.LaughlinE05

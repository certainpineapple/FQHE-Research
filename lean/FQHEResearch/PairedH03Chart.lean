import FQHEResearch.PairedH03Elimination
import FQHEResearch.PairedH03Lattice

/-! Coordinates on the surviving layers of (R.6). -/
namespace FQHEResearch.PairedH03

namespace Shape

def delta (q : Shape) : ℤ := (q.l:ℤ) - q.v
def rows (q : Shape) := min q.l q.v

def branch (b : Bool) (q : Shape) : Prop := if b then q.A = 0 else q.b = 0
instance (b : Bool) (q : Shape) : Decidable (branch b q) := by unfold branch; infer_instance

def chart (b : Bool) (m : ℕ) (d : ℤ) (r : ℕ) : Shape :=
  let l := d.toNat+r
  let v := (-d).toNat+r
  let k := m-3*l-v
  if b then ⟨0,l,k/4,v⟩ else ⟨k/2,l,0,v⟩

theorem chart_data (b : Bool) (m : ℕ) (d : ℤ) (r : ℕ) :
    (chart b m d r).delta = d ∧ (chart b m d r).rows = r ∧
      branch b (chart b m d r) := by
  cases b <;> simp [chart,delta,rows,branch] <;> omega

theorem chart_inverse {b : Bool} {q : Shape} {m : ℕ} (hs : q.size = m) (hb : branch b q) :
    lattice b m q.delta ∧ chart b m q.delta q.rows = q := by
  rcases q with ⟨A,l,B,v⟩
  cases b <;> simp [chart,delta,rows,branch,lattice,size] at * <;> omega

theorem marked_rectangle (q : Shape) :
    markedCost q.l q.v = neutral q.delta + q.rows*(q.rows+q.delta.natAbs) := by
  unfold markedCost
  have : q.l*q.v = q.rows*(q.rows+q.delta.natAbs) := by
    unfold rows delta
    rcases le_total q.l q.v with h | h
    · rw [min_eq_left h, show q.l+((q.l:ℤ)-q.v).natAbs = q.v by omega]
    · rw [min_eq_right h, show q.v+((q.l:ℤ)-q.v).natAbs = q.l by omega, mul_comm]
  rw [this]; rfl

theorem chart_size {m R : ℕ} {b : Bool} {d : ℤ} {r : ℕ}
    (hm : Large m R) (hl : lattice b m d) (hc : neutral d + r*(r+d.natAbs) ≤ R) :
    (chart b m d r).size = m := by
  have hd := chart_data b m d r
  have hh := marked_rectangle (chart b m d r)
  rw [hd.1,hd.2.1] at hh
  have he := marked_small (R:=R) (hh.le.trans hc)
  unfold Large at hm
  cases b <;> simp [size,chart,lattice] at he hl ⊢ <;> omega

theorem shift_regular {q : Shape} (χ : ℕ) (hb : branch false q) :
    q.shift χ = neutral q.delta + q.rows*(q.rows+q.delta.natAbs) := by
  change q.b = 0 at hb
  simp [shift,offset,hb,marked_rectangle]

theorem shift_paired {q : Shape} (hb : branch true q) :
    q.shift 0 = neutral q.delta + q.rows*(q.rows+q.delta.natAbs) := by
  change q.A = 0 at hb
  simp [shift,offset,hb,marked_rectangle]

end Shape
end FQHEResearch.PairedH03

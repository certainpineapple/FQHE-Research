import FQHEResearch.ChargedB06Certificate

/-! Normalize row indices before looking them up. This keeps the large
integer words shared during kernel reduction of a batch. -/

namespace FQHEResearch.ChargedB06

def indexed {α : Type} (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | i+1 => f (i+1)

theorem indexed_eq {α : Type} (f : ℕ → α) : indexed f = f := by
  funext i
  cases i <;> rfl

def Data.fast (d : Data) := indexed fun i =>
  d.nullRow i && (if i < d.m then
    step d.cols.size i (indexed d.u) (d.row i) (d.earlier i) else true)

theorem Data.fast_eq (d : Data) : d.fast = d.test := by
  rw [fast, indexed_eq, indexed_eq]
  rfl

end FQHEResearch.ChargedB06

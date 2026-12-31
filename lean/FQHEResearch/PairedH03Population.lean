import FQHEResearch.PairedH03Sector
import FQHEResearch.PairedH03GraphGrade

/-! The exact two occupations in every allowed ordinary sector. The
size estimates leave enough distinct evaluation nodes even with two
blue variables allowed per node. -/

noncomputable section
namespace FQHEResearch.PairedH03
open MvPolynomial

def blueSize (m : ℕ) (d : ℤ) := ((d+m)/2).toNat
def redSize (m : ℕ) (d : ℤ) := m - blueSize m d
def inputSpace (m j : ℕ) (d : ℤ) := pairSpace (redSize m d) (blueSize m d) (j-neutral d)

variable {m R j : ℕ} {d : ℤ}

structure Population (m R j : ℕ) (d : ℤ) : Prop where
  sum : redSize m d + blueSize m d = m
  charge : (blueSize m d : ℤ) - redSize m d = d
  energy : neutral d ≤ j
  enough : R + blueSize m d / 2 < redSize m d
  red : m + cutoff R < 4 * (redSize m d - R)
  blue : m + cutoff R < 4 * blueSize m d
  bound : 4*R < m
  large : 2 ≤ m
  low : j ≤ R

theorem population (hm : Large m R) (hj : j ≤ R) (hd : d ∈ charges false m j) :
    Population m R j d := by
  obtain ⟨hl,hc⟩ := mem_charges.mp hd
  have hs := neutral_small (hc.trans hj)
  change (d + (m:ℤ))%2 = 0 at hl
  unfold Large at hm
  constructor <;> first | exact hc | exact hj | omega | (simp only [redSize,blueSize]; omega)

theorem Population.grade (h : Population m R j d) :
    Graph.cost (redSize m d + blueSize m d) (blueSize m d) + (j-neutral d) = blockDegree m j := by
  have he := Graph.cost_eq_degree (redSize m d) (blueSize m d) (by rw [h.sum]; exact h.large)
  rw [h.sum,h.charge] at he
  rw [h.sum,blockDegree]
  have := h.energy
  omega

theorem Population.dimension (h : Population m R j d) :
    Module.finrank ℂ (inputSpace m j d) = sector d j := by
  rw [inputSpace,(pair_dimension _ _ _).2,sector,PowerSeries.coeff_X_pow_mul',if_pos h.energy]
  have := h.enough
  have := h.blue
  have := h.bound
  have := h.low
  exact parts_two_eq (by omega) (by omega)

theorem Population.separation {d' : ℤ} (h : Population m R j d)
    (hp : Allowed m j d') (k : ℕ) (hk : min (blueSize m d) (redSize m d-R) ≤ k) :
    smallGroup m d' < k := by
  have hs := neutral_small (hp.fuel.trans h.low)
  have := hp.label
  have := h.red
  have := h.blue
  omega

theorem Population.lt {d' : ℤ} (h : Population m R j d) (h' : Population m R j d')
    (hl : d < d') : blueSize m d < blueSize m d' := by
  have := h.sum
  have := h'.sum
  have := h.charge
  have := h'.charge
  omega

end FQHEResearch.PairedH03

import FQHEResearch.PairedH03Dimensions
import FQHEResearch.PairedH03Summation

/-! Integer labels and the exact two-alphabet rank of each term of Pₘ. -/
noncomputable section
namespace FQHEResearch.PairedH03
open MvPolynomial

def smallGroup (m : ℕ) (d : ℤ) := ((d + m) / 4).toNat
def largeGroup (m : ℕ) (d : ℤ) := m - smallGroup m d
def freeSites (m : ℕ) (d : ℤ) := m - 2*smallGroup m d
def blockDegree (m j : ℕ) := (degree m + j).toNat

variable {m R j : ℕ} {d : ℤ}

structure Allowed (m j : ℕ) (d : ℤ) : Prop where
  label : 4*(smallGroup m d : ℤ) - m = d
  size : smallGroup m d + largeGroup m d = m
  rest : smallGroup m d + freeSites m d = largeGroup m d
  fuel : neutral d ≤ j
  left : j ≤ smallGroup m d
  right : j ≤ freeSites m d

theorem allowed (hm : Large m R) (hj : j ≤ R) (hd : d ∈ charges true m j) :
    Allowed m j d := by
  obtain ⟨hl,hc⟩ := mem_charges.mp hd
  have hs := neutral_small (hc.trans hj)
  change (d + (m:ℤ))%4 = 0 at hl
  unfold Large at hm
  constructor <;> first | exact hc | (simp only [largeGroup,freeSites,smallGroup]; omega)

theorem Allowed.degree_eq (hd : Allowed m j d) :
    6*(smallGroup m d).choose 2 + 2*(largeGroup m d).choose 2 + (j-neutral d) =
      blockDegree m j := by
  have he := paired_degree hd.size
  rw [hd.label] at he
  unfold blockDegree
  have := hd.fuel
  omega

theorem Allowed.dimension (hd : Allowed m j d) :
    Module.finrank ℂ (pairSpace (smallGroup m d) (freeSites m d) (j-neutral d)) =
      sector d j := by
  rw [(pair_dimension _ _ _).2,sector,PowerSeries.coeff_X_pow_mul',if_pos hd.fuel]
  exact parts_two_eq ((Nat.sub_le _ _).trans hd.left) ((Nat.sub_le _ _).trans hd.right)

theorem Allowed.lt {d' : ℤ} (hd : Allowed m j d) (he : Allowed m j d') (h : d < d') :
    smallGroup m d < smallGroup m d' := by
  have := hd.label
  have := he.label
  omega

end FQHEResearch.PairedH03

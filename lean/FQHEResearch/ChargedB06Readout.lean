import FQHEResearch.ChargedB06Contact
import FQHEResearch.ChargedB06Solutions

/-! Contact entries are read directly from the verified integer columns.
The polynomial factors used below arise from those entries, before any
specialization of the positive Jastrow power. -/

namespace FQHEResearch.ChargedB06

def samples (d : Data) (j s : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  (d.sample (corner s 0 0) j, d.sample (corner s 0 1) j,
    d.sample (corner s 1 0) j, d.sample (corner s 1 1) j)

theorem contact_entry {d : Data} {j s : ℕ} {a b c e : ℤ} (p : ℕ)
    (h : samples d j s = (a,b,c,e)) :
    contact p s (d.solution j) = restored p a b c e := by
  simp only [samples, Prod.mk.injEq] at h
  simp only [contact, LinearMap.coe_mk, AddHom.coe_mk, Data.solution_eq,
    h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem seven_factor (p : ℕ) (hp : 1 ≤ p) :
    (7*(p:ℂ)+3) ≠ 0 ∧ (p:ℂ) ≠ 0 := by
  constructor
  · exact_mod_cast (show 7*p+3 ≠ 0 by omega)
  · exact_mod_cast (show p ≠ 0 by omega)

theorem square_factor (p : ℕ) : (3*(p:ℂ)+1)^2 ≠ 0 := by
  apply pow_ne_zero
  exact_mod_cast (show 3*p+1 ≠ 0 by omega)

end FQHEResearch.ChargedB06

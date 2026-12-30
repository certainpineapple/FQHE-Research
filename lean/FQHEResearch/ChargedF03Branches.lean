import FQHEResearch.ChargedF03Counts
import FQHEResearch.ChargedF03Lowest

/-! F.3, first line. Both spaces use the actual spherical integral.
The upper subset has s+3 occupied rows among μ+3, with h vacancies. -/

namespace FQHEResearch.ManyHoles

noncomputable def order (s h : ℕ) : Fin (q s h+1) ≃ Fin (mu s h+1) ⊕ Fin (s+3) :=
  Fintype.equivOfCardEq (by simp [q,mu]; omega)

noncomputable def Cmin (s h p : ℕ) := LinearMap.range (lowest p (order s h))
noncomputable def CF (s h p : ℕ) :=
  LinearMap.range (chargedPowerActualLinear p (mu s h) (q s h))

theorem Cmin_le_CF (s h p : ℕ) : Cmin s h p ≤ CF s h p :=
  lowest_le p (order s h)

theorem Cmin_finrank (s h p : ℕ) (hp : 1 ≤ p) :
    Module.finrank ℂ (Cmin s h p) = minCount s h := by
  rw [Cmin,lowest_finrank _ hp (by unfold q mu; omega),minCount]
  simpa only [show mu s h + 3 - h = s+3 by unfold mu; omega] using
    (Nat.choose_symm (by unfold mu; omega : h ≤ mu s h + 3))

theorem CF_finrank (s h p : ℕ) (hp : 1 ≤ p) :
    Module.finrank ℂ (CF s h p) = cfCount s h := by
  rw [CF,chargedPowerActualLinear_finrank _ _ _ hp (by unfold q mu; omega),
    capacity,cfCount]
  exact (show (N s h + h).choose (N s h) = _ by
    simpa using (Nat.choose_symm (by omega : h ≤ N s h+h)))

end FQHEResearch.ManyHoles

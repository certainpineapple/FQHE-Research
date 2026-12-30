import FQHEResearch.ChargedC02Counts
import FQHEResearch.ChargedB07Counts

/-! Paper II, C02. The scalar energy is allowed to change from one
physical sector to another. No positivity or ground-state condition. -/

open Filter
namespace FQHEResearch.ChargedC02.Rule
open ManyHoles JainA05Eigenspace

variable {p r T : ℕ} (D : Rule p r T) (hp : 1 ≤ p)

/-- Equation (B.44) in the scalar eigenspace, uniformly in the
number of holes once the actual flux is sufficiently large. -/
theorem many_holes (he : D.ClosedEigen hp) :
    ∃ F₀, ∀ s h, F₀ ≤ flux s h p →
      ChargedC01.distinctCount s h ≤ D.multiplicity (q s h) (flux s h p) := by
  obtain ⟨F₀,hF⟩ := eventually_atTop.1 (D.inclusion hp he)
  exact ⟨F₀,fun s h hl => le_trans (ChargedC01.W_bound s h hp)
    (ChargedC01.capped_finrank_le (hF _ hl (q s h)))⟩

/-- The first argument of multiplicity counts particles minus one. -/
theorem one_hole (he : D.ClosedEigen hp) :
    ∀ᶠ n in atTop, 3*n ≤ D.multiplicity (2*n) ((2*p+1)*n-1) := by
  filter_upwards [D.one_hole_space hp he,eventually_ge_atTop 2] with n h hn
  have hc : count (n-2) 1 = 3*n := by
    rw [count,Finset.sum_range_succ,Finset.sum_range_one,term_zero]
    simp [ManyHoles.term,cfCount,symCount,N,q]
    omega
  exact hc ▸ le_trans (one_count (n-2) hp) h

theorem two_holes (he : D.ClosedEigen hp) :
    ∀ᶠ n in atTop, (9*n^2-11*n+8)/2 ≤ D.multiplicity (2*n-1) (p*(2*n-1)+n-1) := by
  filter_upwards [D.two_hole_space hp he,eventually_ge_atTop 3] with n h hn
  have hc := le_trans (two_count (n-3) hp) h
  rwa [TwoHoles.count_two,Nat.sub_add_cancel hn,TwoHoles.visible_closed _ hn] at hc

/-- C02 in physical Hilbert space for 2n+1 and 2n particles, respectively. -/
theorem signed_degeneracy (he : D.ClosedEigen hp) :
    ∀ᶠ n in atTop,
      3*n ≤ Module.finrank ℂ (sector p (D.hamiltonian (2*n) ((2*p+1)*n-1))
        (D.scalar (2*n) ((2*p+1)*n-1))) ∧
      (9*n^2-11*n+8)/2 ≤ Module.finrank ℂ (sector p (D.hamiltonian (2*n-1) (p*(2*n-1)+n-1))
        (D.scalar (2*n-1) (p*(2*n-1)+n-1))) :=
  (D.one_hole hp he).and (D.two_holes hp he)

end FQHEResearch.ChargedC02.Rule

import FQHEResearch.ChargedF06CandidateClusters
import FQHEResearch.JainA05LocalRestriction

/-! The P.24 candidate satisfies every 2–5 particle diagonal test.
This supplies the local part of the proper-slice argument. -/

open MvPolynomial
namespace FQHEResearch.OrderJump
open JainA02RelativeIdeal JainA02PhysicalH0 JainA05LocalKernel JainA05LocalRestriction
open JainA05RankStability.Exterior

theorem omega_mem_K (l p : ℕ) (hl : 3 ≤ l) (hp : 1 ≤ p) : omega l p ∈ K (l+2) p := by
  refine ⟨omega_statistics l p,?_⟩
  intro S hS o ho
  obtain ⟨hs,hu⟩ := (Finset.mem_filter.mp hS).2
  have he : p*S.card.choose 2+residualCut S.card-S.card.choose 2 = cutoff p S.card := by
    interval_cases h : S.card <;> norm_num [cutoff,residualCut,Nat.choose] <;> omega
  rw [← he]
  exact omega_order l p hl hp S o ho hs hu

theorem omega_slice_K {u r : ℕ} (l p : ℕ) (hl : 3 ≤ l) (hp : 1 ≤ p)
    (e : Split (l+2) u r) (d : Exp u) : coefficient e d (omega l p) ∈ K r p :=
  coefficient_K e d (omega_mem_K l p hl hp)

end FQHEResearch.OrderJump

import FQHEResearch.ChargedB04Flux
import FQHEResearch.ChargedB02QPPhysicalPenaltyIntersection

namespace FQHEResearch.SingleQP
open PowerQP

open JainA02PhysicalHilbert JainA02PhysicalH0

/-- The forbidden three-electron sector has a nonzero component for
every nonzero superposition. The cutoff is the one in the full model. -/
theorem trimer_projector_ne (s m : ℕ) (hs : 1≤s)
    (U V W : Label m → Polynomial ℂ) (hUV : PhysicalRows (s*slots m) m U V W)
    (f : Index m → ℂ) (hf : f≠0) :
    lowProjector (chargedQPHeadTriple (2*m+1+1)) (3*s-1)
      (physicalEquiv (slots m) (flux s m) (fluxState s m U V W f)) ≠ 0 := by
  have hm : (0 : Fin (2*m+1+1+3)) ∈ chargedQPHeadTriple (2*m+1+1) := by
    simp [chargedQPHeadTriple]
  intro h
  apply outside_ideal s m hs U V W hUV f hf
  exact (lowProjector_zero_iff _ _ hm _ (fluxState s m U V W f)).mp h

theorem trimer_positive (s m : ℕ) (hs : 1≤s)
    (U V W : Label m → Polynomial ℂ) (hUV : PhysicalRows (s*slots m) m U V W)
    (f : Index m → ℂ) (hf : f≠0) :
    let x := physicalEquiv (slots m) (flux s m) (fluxState s m U V W f)
    0 < (@inner ℂ _ _ x (lowProjector (chargedQPHeadTriple (2*m+1+1)) (3*s-1) x)).re := by
  intro x
  rw [lowProjector_expectation]
  exact pow_pos (norm_pos_iff.mpr (trimer_projector_ne s m hs U V W hUV f hf)) _

/-- One cluster already yields a strictly positive lower bound
for the full two-through-five-body expectation.
No comparison of different positive energies is asserted. -/
theorem energy_positive (s m : ℕ) (hs : 1≤s)
    (U V W : Label m → Polynomial ℂ) (hUV : PhysicalRows (s*slots m) m U V W)
    (f : Index m → ℂ) (hf : f≠0) (g : ℕ→ℝ) (hg : ∀ k,2≤k→k≤5→0<g k) :
    let x := physicalEquiv (slots m) (flux s m) (fluxState s m U V W f)
    0 < (@inner ℂ _ _ x (H0 s g x)).re := by
  intro x
  rw [H0_expectation]
  have hnonneg : ∀ T∈activeClusters (slots m),
      0 ≤ g T.card*‖lowProjector T (cutoff s T.card) x‖^2 := by
    intro T hT
    have ht : 2≤T.card ∧ T.card≤5 := (Finset.mem_filter.mp hT).2
    exact mul_nonneg (hg _ ht.1 ht.2).le (sq_nonneg _)
  have hS : chargedQPHeadTriple (2*m+1+1) ∈ activeClusters (slots m) := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,by rw [chargedQPHeadTriple_card]; decide⟩
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnonneg hS)
  rw [chargedQPHeadTriple_card,show cutoff s 3=3*s-1 by simp [cutoff]]
  exact mul_pos (hg _ (by decide) (by decide))
    (pow_pos (norm_pos_iff.mpr (trimer_projector_ne s m hs U V W hUV f hf)) _)

end FQHEResearch.SingleQP

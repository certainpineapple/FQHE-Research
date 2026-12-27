import FQHEResearch.JainA05ProbeSelection

/-! Paper I, §12. A spectator coefficient of the measured eigenvalue
equation. The vanishing applies to either exchange character, and
uses no condition on the signs of the interaction coefficients. -/

open MvPolynomial
namespace FQHEResearch.JainA05ProbeTerms
open JainA02RelativeIdeal JainA02PhysicalH0 JainA05RankStability.Exterior
open JainA05Detector JainA05LocalAction JainA05LocalRestriction JainA05LocalRelabel
open JainA05NestedAction JainA05BodySum JainA05ProbeExchange JainA05ProbeIdeal
open JainA05ProbeSelection JainA05LocalKernel JainA08Orbit

variable {N u q p r : ℕ}

/-- The common local matrices on all ordered splittings, evaluated
on a single input polynomial. -/
def OnState (r : ℕ) (h : ∀ j, Action j) (F : P N)
    (Y : Finset (Fin (N+1)) → P N) : Prop :=
  ∀ {a j : ℕ} (f : Split N a j), 1 ≤ j → j+1 ≤ r → Y (insideSet f) = extend f (h j) F

noncomputable def measure (p : ℕ) (e : Split N u (ambient q)) (d : Exp u)
    (w : Fin (q+1) → ℂ) : P N →ₗ[ℂ] ℂ :=
  (detector p w).comp (coefficient e d)

theorem group_order (e : Split N u (ambient q)) (i : Fin (q+1))
    {F : P N} (hF : F ∈ K N p) :
    F ∈ relativeIdeal (inIdx e (slot i 0)) ((triple i).image (inIdx e)) (3*p-1) := by
  have hc : ((triple i).image (inIdx e)).card = 3 := by
    rw [Finset.card_image_of_injective _ (inIdx_inj e),triple_card]
  have hs : (triple i).image (inIdx e) ∈ activeClusters N := by
    simp [activeClusters,hc]
  have h := hF.2 _ hs _ (Finset.mem_image_of_mem (inIdx e) (slot_mem i 0))
  simpa [hc,cutoff] using h

theorem measure_zero (hp : 1 ≤ p) (e : Split N u (ambient q)) (d : Exp u)
    (w : Fin (q+1) → ℂ) {F : P N} (hF : F ∈ K N p) :
    measure p e d w F = 0 :=
  missed hp w 0 _ (coefficient_relative e d (group_order e 0 hF))

theorem measure_miss (hp : 1 ≤ p) (e : Split N u (ambient q)) (d : Exp u)
    (w : Fin (q+1) → ℂ) {F : P N} (hF : F ∈ K N p)
    {h : ∀ j, Action j} {Y : Finset (Fin (N+1)) → P N}
    (hy : OnState (q+1) h F Y) {S : Finset (Fin (N+1))}
    (hs : S ∈ bodySets N (q+1)) (hn : S ∉ Finset.univ.image (JainA05ProbeSelection.pick e)) :
    measure p e d w (Y S) = 0 := by
  obtain ⟨h₂,hq⟩ := body_mem.mp hs
  obtain ⟨i,hi⟩ := not_pick e hq hn
  have hlt : S.card < N+1 := by
    have hle := Finset.card_le_univ (insideSet e)
    rw [inside_card,Fintype.card_fin] at hle
    unfold ambient at hle
    omega
  obtain ⟨a,f,hf⟩ := inside_exists S (show S.card = S.card-1+1 by omega) hlt
  rw [← hf,hy f (by omega) (by omega)]
  refine missed hp w i _ (coefficient_relative e d (extend_relative f _ ?_
    (Finset.mem_image_of_mem _ (slot_mem i 0)) (group_order e i hF)))
  intro j hj
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hj
  rw [hf]
  exact hi l hl

end FQHEResearch.JainA05ProbeTerms

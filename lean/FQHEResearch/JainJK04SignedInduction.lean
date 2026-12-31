import FQHEResearch.JainJK04SignedTotal

namespace FQHEResearch.JainJK04SignedInduction
open JainA06 JainA08Occupation JainA02PhysicalHilbert JainA02FluxBasis
open JainJK04SignedTotal

variable {M p : ℕ} {t : ℂ} {A : LocalFamily M}

/-- On every allowed n-body vector each net n-body local
operator must vanish. Proved by increasing particle number
using actual physical spectator slicing. Signed cancellations
are permitted inside the net size operator. -/
theorem net_on_allowed (h : SignedMatches p t A) :
    ∀ n,1≤n→n≤5→∀ f : FluxSpace n M,Statistics p f.val→
      TargetAt p t (physicalEquiv n M f)→A n (physicalEquiv n M f)=0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih=>
    intro hn hn5 f hs ht
    have hb:=target_before t hs ht
    have lower (j : ℕ) (hj : 1≤j) (hjn : j<n) :
        sizeAction A j (physicalEquiv n M f)=0 := by
      apply sizeAction_zero
      intro S hS v
      let e:=frame S hS
      change A j (sliceH e v (physicalEquiv n M f))=0
      rw [sliceH_apply]
      exact ih j hjn hj (by omega) (slice e v f)
        (slice_stats e v hs) (proper_targetAt t hb hjn hn5 e v)
    have hz := (h n hn hn5 f hs).mpr ht
    rw [total_eq_full A hn _ lower] at hz
    exact (sizeAction_full_iff A hs).mp hz

theorem net_on_proper (h : SignedMatches p t A) {n : ℕ} (hn5 : n≤5)
    {f : FluxSpace n M} (hb : Before p f.val) (j : ℕ) (hj : 1≤j) (hjn : j<n) :
    sizeAction A j (physicalEquiv n M f)=0 := by
  apply sizeAction_zero
  intro S hS v
  let e:=frame S hS
  change A j (sliceH e v (physicalEquiv n M f))=0
  rw [sliceH_apply]
  exact net_on_allowed h j hj (by omega) (slice e v f)
    (slice_stats e v hb.stats) (proper_targetAt t hb hjn hn5 e v)

/-- Every rejected highest-order witness whose proper clusters
are allowed forces a nonzero action of the net local operator
at its own body size, regardless of signed cancellations. -/
theorem net_forced (h : SignedMatches p t A) {n : ℕ} (hn : 1≤n) (hn5 : n≤5)
    {f : FluxSpace n M} (hb : Before p f.val)
    (ht : ¬TargetAt p t (physicalEquiv n M f)) :
    A n (physicalEquiv n M f)≠0 := by
  intro hz
  apply ht
  apply (h n hn hn5 f hb.stats).mp
  rw [total_eq_full A hn _ (net_on_proper h hn5 hb)]
  exact (sizeAction_full_iff A hb.stats).mpr hz

end FQHEResearch.JainJK04SignedInduction

import FQHEResearch.PairedH03Range

/-! Induction over the actual neutral charges of maximal pair restrictions. -/
noncomputable section
namespace FQHEResearch.PairedH03
open MvPolynomial Finset JainA02RelativeIdeal JainA02GroupingShiftBridge
open JainA02MaximalPairs JainA02CompactPairing JainA02CanonicalPairs

variable {N R j : ℕ} {V : Submodule ℂ (P N)}

theorem pure_bound (hm : Large (N+1) R) (hj : j ≤ R) (h : ∀ p ∈ V, PurePair N j p)
    (S : Finset ℤ) (hs : S ⊆ charges true (N+1) j)
    (hsupp : ∀ p ∈ V, ∀ τ, TopPair p τ → charge τ ∈ S) :
    Module.finrank ℂ V ≤ ∑ d ∈ S, sector d j := by
  induction S using Finset.induction_on_max generalizing V with
  | h0 =>
    have hv : V = ⊥ := by
      apply eq_bot_iff.mpr
      intro p hp
      rw [Submodule.mem_bot]
      by_contra hn
      obtain ⟨ρ,hρ⟩ := top_exists hn
      simpa using hsupp p hp ρ hρ
    rw [hv]; simp
  | step d S hlt ih =>
    rw [sum_insert (fun h' => (hlt d h').false)]
    have hsub : S ⊆ charges true (N+1) j := fun x hx => hs (mem_insert_of_mem hx)
    have hsmall (p) (hp : p ∈ V) (τ) (ht : TopPair p τ) (hne : charge τ ≠ d) :
        charge τ ∈ S := (mem_insert.mp (hsupp p hp τ ht)).resolve_left hne
    by_cases hex : ∃ p ∈ V, ∃ ρ, TopPair p ρ ∧ charge ρ = d
    · obtain ⟨p,hp,ρ,ht,rfl⟩ := hex
      letI := pure_finite h
      let L := compactRead V ρ ht.valid
      let U := (LinearMap.ker L).map V.subtype
      have hu : U ≤ V := by
        rintro _ ⟨x,_,rfl⟩
        exact x.prop
      have hl : Module.finrank ℂ (LinearMap.range L) ≤ sector (charge ρ) j := by
        apply pure_rank hm hj h ht.valid (hs (mem_insert_self _ _))
        intro q hq τ hτ
        rcases mem_insert.mp (hsupp q hq τ hτ) with he|he
        · exact he.le
        · exact (hlt _ he).le
      have ht' : ∀ q ∈ U, ∀ τ, TopPair q τ → charge τ ∈ S := by
        rintro _ ⟨x,hx,rfl⟩ τ hτ
        refine hsmall _ x.prop τ hτ ?_
        intro he
        have hn := (equal_pair_count_nonzero x.val (h _ x.prop).mem.2.1.sym τ ρ hτ.valid
          ht.valid (by unfold charge at he; omega)).mp hτ.active
        exact compact_restriction_nonzero ρ ht.valid _ _ rfl rfl _ hn hx
      have hi := ih (V:=U) (fun q hq => h _ (hu hq)) hsub ht'
      unfold U at hi
      rw [Submodule.finrank_map_subtype_eq] at hi
      rw [← L.finrank_range_add_finrank_ker]
      exact Nat.add_le_add hl hi
    · refine le_trans (ih h hsub ?_) (Nat.le_add_left _ _)
      exact fun p hp τ ht => hsmall _ hp _ ht (fun he => hex ⟨p,hp,τ,ht,he⟩)

theorem pure_upper (hm : Large (N+1) R) (hj : j ≤ R)
    (h : ∀ p ∈ V, PurePair N j p) :
    Module.finrank ℂ V ≤ count true (N+1) j := by
  refine pure_bound hm hj h _ (Subset.refl _) ?_
  intro p hp τ ht
  obtain ⟨ha,he⟩ := h p hp
  exact (top_quotient ht ha.2.1 he hm ha.1 rfl rfl).1

end FQHEResearch.PairedH03

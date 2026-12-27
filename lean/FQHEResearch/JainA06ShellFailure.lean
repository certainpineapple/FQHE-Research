import FQHEResearch.JainA06ShellTriple
import FQHEResearch.JainA06ShellTrial

/-! The term excluding a trial state must exist at that size.
Three-body and low four-body terms cannot exclude trials that
already satisfy the corresponding lower-body conditions. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02OriginalEq13 JainA01OriginalHamiltonian JainA01HighestProjection
open JainA02PhysicalAdjoint JainA02FluxHilbert JainA05LocalKernel

variable {p k n M j m s : ℕ} {I : Type} {L : I → ShellTerm p}

theorem KTest.prefix_satisfies {q : Direction k M} (h : KTest p q)
    {f : FluxSpace n M} (hs : Statistics p f.val)
    (hp : Prefix p j (physicalEquiv n M f)) (hk : k < j) :
    Satisfies q (physicalEquiv n M f) := by
  intro S
  rw [subset_zero_iff]
  intro he v
  apply h.pass
  rw [sliceH_apply,localK_mem,K_levels]
  let e := frame S he
  refine ⟨slice_stats _ _ hs,?_⟩
  intro r hl _ hu T ht
  have hc := Finset.card_le_univ T
  rw [Fintype.card_fin] at hc
  have H := hp r hl (by omega) hu (T.map (inside e)) ((Finset.card_map _).trans ht)
  simpa only [sliceH_apply] using slice_high e T v _ _ H

theorem low_satisfies (q : Direction k M) (hq : q.m < cutoff p (k+1))
    {x : H n M} (hx : Level p k x) : Satisfies q x := by
  intro S
  rw [subset_zero_iff]
  intro h v
  let e := frame S h
  have hs := slice_high e Finset.univ v (cutoff p (k+1)) x (by rw [frame_set]; exact hx S h)
  intro r
  have hh : descendant q r ∈ lowRelativeSpan Finset.univ (cutoff p (k+1)) :=
    excluded_le_low (fun _ : Unit => q) (fun _ => hq)
      (Submodule.subset_span ⟨(),r,rfl⟩)
  exact (Submodule.mem_orthogonal _ _).mp (high_le_low_orthogonal _ _ hs) _ hh

theorem failure_degree (q : Direction k M) {f : FluxSpace n M} (ht : Trial p j m f)
    (h : ¬ Satisfies q (physicalEquiv n M f)) (he : k = n) : q.m = m := by
  subst n
  by_contra hne
  exact h ((satisfies_self q ht.stats).mpr (Pass.distinct _ ht.peak hne))

theorem failing_term (hp : 1 ≤ p) (h : UniqueShells L)
    {f : FluxSpace (size s) (cap p s)} (ht : Trial p j m f)
    (hj : 2 ≤ j) (hx : ¬ Target p (physicalEquiv _ _ f)) :
    ∃ i, (L i).k ≤ size s ∧
      ((L i).k = size s → (L i).m = m) ∧
      (3 ≤ j → (L i).k ≠ 2) ∧
      (4 ≤ j → (L i).k = 3 → (L i).m ≠ deficit p 3) := by
  have hfail : ¬ ∀ i, Satisfies ((L i).q s) (physicalEquiv _ _ f) := by
    intro hz
    apply hx
    apply (target_shell hp s f ht.stats).mpr
    exact (h s f ht.stats).mp
      ⟨ht.prefixOrders 1 (by decide) (by omega) (by decide),hz⟩
  push_neg at hfail
  obtain ⟨i,hi⟩ := hfail
  refine ⟨i,le_of_not_gt (fun he => hi (satisfies_absent _ _ he)),?_,?_,?_⟩
  · intro he
    rw [← (L i).degree s]
    exact failure_degree _ ht hi he
  · intro h3 he
    exact hi ((triple_test hp h i he s).prefix_satisfies ht.stats ht.prefixOrders (by omega))
  · intro h4 he hm
    apply hi
    apply low_satisfies (p:=p)
    · rw [(L i).degree,hm,he]
      exact (column_spec hp (n:=3) (by decide) (by decide)).2.2.2.2
    · exact ht.prefixOrders _ (by omega) (by omega) (by omega)

end FQHEResearch.JainA06

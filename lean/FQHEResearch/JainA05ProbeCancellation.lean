import FQHEResearch.JainA05ProbeTerms

/-! Paper I, §12. The two exchange characters cancel. The surviving
sum is 3^k copies of one term, even for signed Hamiltonians. -/

open MvPolynomial
namespace FQHEResearch.JainA05ProbeCancellation
open JainA02RelativeIdeal JainA05RankStability.Exterior
open JainA05Detector JainA05LocalAction JainA05LocalRestriction JainA05LocalRelabel
open JainA05NestedAction JainA05BodySum JainA05ProbeExchange JainA05ProbeTerms
open JainA05ProbeSelection JainA05LocalKernel JainA08Orbit

variable {N u q p : ℕ} {h : ∀ j, Action j} {F : P N} {Y : Finset (Fin (N+1)) → P N}

theorem measure_pick (hq : 1 ≤ q) (e : Split N u (ambient q)) (d : Exp u)
    (w : Fin (q+1) → ℂ) (hF : F ∈ K N p) (hy : OnState (q+1) h F Y)
    (a : Selection q) :
    measure p e d w (Y (JainA05ProbeSelection.pick e a)) =
      detector p w (extend (split q) (h q) (coefficient e d F)) := by
  let τ := shuffle (swaps a)
  let σ := liftPerm e τ
  let f := combine e (split q)
  have hh : character p τ • rename σ F = F := by
    rw [(statistics_iff p F).mp hF.1,show character p σ = character p τ from
      lift_character e p τ,smul_smul,character_square,one_smul]
  rw [pick_relabel,hy _ hq le_rfl]
  change detector p w (coefficient e d (extend (relabel f σ) (h q) F)) = _
  conv_lhs => rw [← hh,map_smul,extend_relabel,map_smul]
  rw [show σ = liftPerm e τ from rfl,JainA05LocalRestriction.coefficient_perm,
    map_smul,smul_eq_mul]
  rw [show τ = shuffle (swaps a) from rfl,detector_shuffle,← mul_assoc,
    character_square,one_mul]
  exact congrArg (detector p w) (coefficient_extend e (split q) (h q) d F)

theorem isolate (hp : 1 ≤ p) (hq : 1 ≤ q) (e : Split N u (ambient q))
    (d : Exp u) (w : Fin (q+1) → ℂ) (hF : F ∈ K N p) (hy : OnState (q+1) h F Y)
    {b E : ℂ} (he : b • F + ∑ S ∈ bodySets N (q+1), Y S = E • F) :
    detector p w (extend (split q) (h q) (coefficient e d F)) = 0 := by
  classical
  have hzero := congrArg (measure p e d w) he
  rw [map_add,map_sum,map_smul,map_smul,measure_zero hp e d w hF,
    smul_zero,smul_zero,zero_add] at hzero
  have hsub : Finset.univ.image (JainA05ProbeSelection.pick e) ⊆ bodySets N (q+1) := by
    intro S hS
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hS
    rw [body_mem,pick_card]
    exact ⟨by omega,le_rfl⟩
  rw [← Finset.sum_subset hsub (fun S hs hn => measure_miss hp e d w hF hy hs hn),
    Finset.sum_image (pick_inj e).injOn] at hzero
  simp only [measure_pick hq e d w hF hy,Finset.sum_const,nsmul_eq_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast
    (Finset.card_pos.mpr (Finset.univ_nonempty : (Finset.univ : Finset (Selection q)).Nonempty)).ne')

end FQHEResearch.JainA05ProbeCancellation

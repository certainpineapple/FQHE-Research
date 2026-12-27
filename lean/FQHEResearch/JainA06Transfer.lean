import FQHEResearch.JainA06OneBody

/-! §14. Matching at j particles forces each j-body projector to
annihilate every j-body slice of any higher witness. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02GlobalRaise JainA02PhysicalDelta JainA02DeltaRelativeMinimum
open JainA02TargetClusterOrder JainA02AlgebraicZeroUpper

variable {M N p j : ℕ} {I : Type} {L : I → Term M}

def Target (p : ℕ) (x : H N M) : Prop :=
  Prefix p 5 x ∧ Satisfies (sixDirection p M) x

def Matches (p : ℕ) (L : I → Term M) : Prop :=
  ∀ n, 1 ≤ n → n ≤ 5 → ∀ f : FluxSpace n M, Statistics p f.val →
    (Kernel L (physicalEquiv n M f) ↔ Target p (physicalEquiv n M f))

theorem proper_slice_target {f : FluxSpace N M} (hb : Before p f.val)
    (hj : j < N) (hu : N ≤ 5) {J : Type*} [Fintype J]
    (e : Fin (N+1) ≃ Fin (j+1) ⊕ J) (v : J → Fin (M+1)) :
    Target p (physicalEquiv j M (slice e v f)) := by
  refine ⟨?_,satisfies_absent _ _ (by omega)⟩
  intro r hr _ ht S hS
  have hc := Finset.card_le_univ S
  rw [Fintype.card_fin] at hc
  obtain ⟨o,ho⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hcard : (S.map (inside e)).card = r+1 := (Finset.card_map _).trans hS
  have h := hb.proper (S.map (inside e)) (by omega) (by omega) (by omega)
    (inside e o) (Finset.mem_map_of_mem _ ho)
  rw [hcard] at h
  rw [high_relative_iff S _ _ o ho]
  exact (slice_relative_iff e S o ho _ f).mp h v

theorem pair_target (hm : p-1 ≤ M) :
    ∃ f : FluxSpace 1 M, Statistics p f.val ∧ physicalEquiv 1 M f ≠ 0 ∧
      Target p (physicalEquiv 1 M f) := by
  let f : FluxSpace 1 M := ⟨Delta 1 ^ (p-1),pair_flux hm⟩
  have hn : f ≠ 0 := fun h => pow_ne_zero _ (Delta_ne 1) (congrArg Subtype.val h)
  refine ⟨f,Delta_stats rfl,(map_ne_zero_iff _ (physicalEquiv 1 M).injective).mpr hn,
    ?_,satisfies_absent _ _ (by decide)⟩
  intro j hj _ _ S hS
  have hh := Finset.card_le_univ S
  rw [Fintype.card_fin] at hh
  have h2 : j = 1 := by omega
  subst j
  rw [Finset.eq_univ_of_card S (by simp [hS])]
  exact Submodule.subset_span ⟨f,p-1,0,le_rfl,Subtype.ext (Delta_raising _ _),
    (weight_grade f).mpr (pair_power_grade _),rfl⟩

theorem one_trivial (hm : p-1 ≤ M) {q : Direction 0 M}
    (h : ∀ f : FluxSpace 1 M, Statistics p f.val →
      Target p (physicalEquiv 1 M f) → Satisfies q (physicalEquiv 1 M f)) :
    q.v = 0 := by
  obtain ⟨f,hf,hn,ht⟩ := pair_target hm
  let S : Finset (Fin 2) := {0}
  have hc : S.card = 0+1 := by simp [S]
  have hs := (subset_zero_iff _ _ _).mp (h f hf ht S) hc
  by_contra he
  exact hn (slice_separates (frame S hc) _ (fun v => one_pass_zero q he (hs v)))

theorem lower_satisfies (hm : p-1 ≤ M) (h : Matches p L) {f : FluxSpace N M}
    (hb : Before p f.val) (hu : N ≤ 5) (i : I) (hj : (L i).k < N) :
    Satisfies (L i).dir (physicalEquiv N M f) := by
  obtain ⟨j,q,hq⟩ : ∃ (j : ℕ) (q : Direction j M), L i = ⟨j,q⟩ :=
    ⟨(L i).k,(L i).dir,rfl⟩
  rw [hq] at hj ⊢
  change j < N at hj
  intro S
  rw [subset_zero_iff]
  intro hc v
  cases j with
  | zero =>
    apply pass_of_zero
    apply one_trivial hm
    intro g hg ht
    have hz := (h 1 (by decide) (by decide) g hg).mpr ht i
    rw [hq] at hz
    exact hz
  | succ j =>
    let e := frame S hc
    have hs := slice_stats e v hb.stats
    have hz := (h (j+1) (by omega) (by omega) _ hs).mpr (proper_slice_target hb hj hu e v) i
    rw [hq] at hz
    rw [sliceH_apply]
    exact (satisfies_self q hs).mp hz

end FQHEResearch.JainA06

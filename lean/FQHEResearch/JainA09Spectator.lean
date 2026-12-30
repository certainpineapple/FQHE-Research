import FQHEResearch.JainA09SixLocal
import FQHEResearch.JainA06Slices
import FQHEResearch.JainA01OriginalHamiltonian

/-! Paper I, §27. All internal clustering constraints pass to and
from spectator coefficients. This proves the six-body minimum for
the unrestricted physical H₀ kernel at every flux. -/

namespace FQHEResearch.JainA09Spectator
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA01OriginalHamiltonian
open FQHEResearch.JainA01SpectatorLadders
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA08Occupation
open FQHEResearch.JainA09Internal
open FQHEResearch.JainA09SixLocal
open FQHEResearch.JainA06

variable {N M p k : ℕ} {J : Type*} [Fintype J]

theorem internal_slices (e : Fin (N+1) ≃ Fin (k+1) ⊕ J) (f : FluxSpace N M) :
    physicalEquiv _ _ f ∈ internal (Finset.univ.map (inside e)) p ↔
      ∀ v, physicalEquiv _ _ (slice e v f) ∈ internal Finset.univ p := by
  simp only [internal_mem,relativeH_mem]
  constructor
  · intro h v T ht _ o ho
    have ha : T.map (inside e) ∈ activeClusters N := by
      simpa [activeClusters] using ht
    have hm := h _ ha (Finset.map_subset_map.mpr (Finset.subset_univ T))
      (inside e o) (Finset.mem_map_of_mem (inside e) ho)
    rw [Finset.card_map,slice_relative_iff e T o ho] at hm
    exact hm v
  · intro h T ht hT o ho
    let U := Finset.univ.filter (fun i => inside e i ∈ T)
    have he : T = U.map (inside e) := by
      ext i
      constructor
      · intro hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp (hT hi)
        exact Finset.mem_map_of_mem _ (Finset.mem_filter.mpr ⟨hj,hi⟩)
      · intro hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
        exact (Finset.mem_filter.mp hj).2
    rw [he] at ht ho ⊢
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp ho
    have hu : U ∈ activeClusters k := by simpa [activeClusters] using ht
    rw [Finset.card_map,slice_relative_iff e U a ha]
    exact fun v => h v U hu (Finset.subset_univ _) a ha

theorem all_flux_six (hp : 0 < p) (f : FluxSpace N M) (hs : Statistics p f.val)
    (S : Finset (Fin (N+1))) (hS : S.card = 6)
    (hi : physicalEquiv _ _ f ∈ internal S p) :
    physicalEquiv _ _ f ∈ highRelativeSpan S (sixCut p) := by
  let e := frameFor S hS
  have he : Finset.univ.map (inside (k:=5) e) = S := frame_clusterSet S hS
  rw [← he,internal_slices e f] at hi
  rw [← he,slice_high_iff e Finset.univ]
  intro v
  rw [sliceH_apply]
  exact internal_high hp ⟨(exchange_iff p _).mpr (slice_stats e v hs),hi v⟩

end FQHEResearch.JainA09Spectator

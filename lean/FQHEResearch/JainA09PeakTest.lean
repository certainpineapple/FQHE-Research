import FQHEResearch.JainA09Profile
import FQHEResearch.JainA09Tensor
import FQHEResearch.JainA09Comparison

/-! Paper I, §27. On a peak it suffices to read the literal
coefficient functional once, even away from closed shells. -/

namespace FQHEResearch.JainA09PeakTest
open FQHEResearch
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02LadderAlgebra
open FQHEResearch.JainA01HighestProjection
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA01DirectionalQ
open FQHEResearch.JainA01OriginalHamiltonian
open FQHEResearch.JainA08Occupation
open FQHEResearch.JainA06
open FQHEResearch.JainA09Tensor
open FQHEResearch.JainA09Profile
open FQHEResearch.JainA09SixLocal
open FQHEResearch.JainA09Spectator
open FQHEResearch.JainA09Internal
open FQHEResearch.JainA09Comparison
open FQHEResearch.JainA09Coefficients

variable {N M p : ℕ} {J : Type*} [Fintype J]
  (e : Fin (N+1) ≃ Fin 6 ⊕ J)

theorem stats_iff (x : H 5 M) :
    x ∈ exchangeSpace p M ↔ Statistics p (polynomial 5 M x) := by
  obtain ⟨f,rfl⟩ := (physicalEquiv 5 M).surjective x
  rw [polynomial_apply,exchange_iff]

theorem direction_peak (x : H N M)
    (hp : x ∈ peakSpace (cluster e) (sixCut p))
    (hs : ∀ v, sliceH e v x ∈ exchangeSpace p M) :
    directionalQ e p M x = 0 ↔ ∀ v, ell p (polynomial 5 M (sliceH e v x)) = 0 := by
  have hm (v) : sliceH e v x ∈ statPeak p M := ⟨(extract_peak e x _).mp hp v,hs v⟩
  have he (v) : @inner ℂ _ _ (localDirection p M) (sliceH e v x) =
      ell p (polynomial 5 M (sliceH e v x)) := by
    rw [localDirection,statPeakProj_adjoint,statPeakProj_self _ _ _ (hm v),rawLocalRiesz_inner]
    rfl
  rw [directionalQ_zero_iff]
  constructor
  · intro h v
    rw [← he]
    exact h v 0
  · intro h v r
    change @inner ℂ _ _ _ (sliceH e v x) = 0
    cases r with
    | zero => exact (he v).trans (h v)
    | succ r =>
      have hr := ((peak_mem _ _ _).mp (hm v).1).1
      rw [descent,← transport_raise_adjoint,hr,inner_zero_right]

theorem internal_extract (x : H N M) :
    x ∈ internal (cluster e) p ↔ ∀ v, sliceH e v x ∈ internal Finset.univ p := by
  obtain ⟨f,rfl⟩ := (physicalEquiv N M).surjective x
  simpa only [cluster,sliceH_apply] using internal_slices (p:=p) e f

theorem six_peak_iff (S : Finset (Fin (N+1))) (hS : S.card = 6) (x : H N M)
    (hs : ∀ v, sliceH (frameFor S hS) v x ∈ exchangeSpace p M) :
    (∀ v, polynomial 5 M (sliceH (frameFor S hS) v x) ∈ allowedSix p) ↔
      x ∈ sixPeak S p := by
  let d := frameFor S hS
  have he : cluster (k:=5) d = S := frame_clusterSet _ _
  have hh := extract_peak d x (sixCut p)
  have hi := internal_extract (p:=p) d x
  rw [he] at hh hi
  rw [sixPeak,Submodule.mem_inf,Submodule.mem_inf,LinearMap.mem_ker,QAt,dif_pos hS]
  simp only [allowedSix,Submodule.mem_inf,profile_iff,LinearMap.mem_ker]
  constructor
  · intro h
    have hp := hh.mpr (fun v => (h v).1.1)
    refine ⟨hp,hi.mpr (fun v => (h v).1.2.2),?_⟩
    exact (direction_peak d x (by rw [he]; exact hp) hs).mpr (fun v => (h v).2)
  · rintro ⟨hp,hu,hq⟩ v
    exact ⟨⟨hh.mp hp v,(stats_iff _).mp (hs v),hi.mp hu v⟩,
      (direction_peak d x (by rw [he]; exact hp) hs).mp hq v⟩

end FQHEResearch.JainA09PeakTest

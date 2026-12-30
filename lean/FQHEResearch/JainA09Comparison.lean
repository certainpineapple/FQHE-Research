import FQHEResearch.JainA09Spectator
import FQHEResearch.JainA09Direction
import FQHEResearch.JainA09Rule
import FQHEResearch.JainA09Leading

/-! Paper I, §27. Compare the multiplet description of the pole
test to the full Hamiltonian, with independently positive weights. -/

namespace FQHEResearch.JainA09Comparison
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA01OriginalHamiltonian
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA01HighestProjection
open FQHEResearch.JainA08Occupation
open FQHEResearch.JainA09Internal
open FQHEResearch.JainA09Invariant
open FQHEResearch.JainA09Rule
open FQHEResearch.JainA09Direction
open FQHEResearch.JainA09Leading
open FQHEResearch.JainA09Spectator
open FQHEResearch.JainA09Minimum
open FQHEResearch.JainA09Budget
open FQHEResearch.JainA09Descent

variable {N M n p h : ℕ} {f : FluxSpace N M}
variable {S : Finset (Fin (N+1))}

noncomputable def sixPeak (S : Finset (Fin (N+1))) (p : ℕ) : Submodule ℂ (H N M) :=
  peakSpace S (sixCut p) ⊓ (internal S p ⊓ LinearMap.ker (QAt p S))

def Passes (p : ℕ) (x : H N M) : Prop :=
  ∀ S : Finset (Fin (N+1)), S.card = 6 → x ∈ accepted S (sixCut p) (sixPeak S p)

theorem six_rule (hS : S.card = 6) (ht : 2*sixCut p ≤ 6*M) :
    accepted S (sixCut p) (sixPeak (M:=M) S p) =
      highRelativeSpan S (sixCut p) ⊓
      (highRelativeSpan S (sixCut p+1) ⊔ (internal S p ⊓ LinearMap.ker (QAt p S))) := by
  obtain ⟨o,ho⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  exact rotation_rule ho (by rw [hS]; exact ht) ((internal_invariant S p).inf (Q_invariant S hS p))

theorem passes_jet (ht : 2*sixCut p ≤ 6*M) (hb : Passes p (physicalEquiv _ _ f)) :
    SixJet p f.val := by
  apply leading_six
  intro S hs
  have hm := hb S hs
  rw [six_rule hs ht] at hm
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hm.2
  exact ⟨hm.1,Submodule.mem_sup.mpr ⟨a,ha,b,hb.1,he⟩⟩

theorem passes_Q (ht : 2*sixCut p ≤ 6*M) {x : H N M} (hb : Passes p x)
    (S : Finset (Fin (N+1))) : QAt p S x = 0 := by
  by_cases hs : S.card = 6
  · have hm := hb S hs
    rw [six_rule hs ht] at hm
    have hn : S.Nonempty := Finset.card_pos.mp (by omega)
    exact LinearMap.mem_ker.mp ((sup_le (above_Q S hn p) inf_le_right) hm.2)
  · simp [QAt,hs]

variable (g : ℕ → ℝ) (g6 : ℝ) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6)
include hg hg6

theorem original_passes (hp : 0 < p) (ht : 2*sixCut p ≤ 6*M)
    (hs : Statistics p f.val) (h : originalH p g g6 (physicalEquiv _ _ f) = 0) :
    Passes p (physicalEquiv _ _ f) := by
  obtain ⟨h0,hQ⟩ := (originalH_zero_iff p g g6 hg hg6 _).mp h
  intro S hS
  have hi := internal_mono (Finset.subset_univ S) p ((H0_internal p g hg f).mp h0)
  rw [six_rule hS ht]
  exact ⟨all_flux_six hp f hs S hS hi,Submodule.mem_sup.mpr ⟨0,Submodule.zero_mem _,_,⟨hi,LinearMap.mem_ker.mpr (hQ S)⟩,zero_add _⟩⟩

theorem extra_flux (s : Shell N M n p h) (hs : Statistics p f.val) :
    Passes p (physicalEquiv _ _ f) ↔ originalH p g g6 (physicalEquiv _ _ f) = 0 := by
  have ht : 2*sixCut p ≤ 6*M := by
    have hn := s.large
    have hm := s.flux
    have hprod := Nat.mul_le_mul_right p (show 6 ≤ 2*n by omega)
    unfold sixCut
    omega
  refine ⟨fun hb => ?_, original_passes g g6 hg hg6 s.pos ht hs⟩
  rw [originalH_zero_iff p g g6 hg hg6]
  exact ⟨six_jet_H0 s (passes_jet ht hb) hs g hg,passes_Q ht hb⟩

end FQHEResearch.JainA09Comparison

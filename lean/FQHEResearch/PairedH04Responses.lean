import FQHEResearch.PairedH04FourLabels
import FQHEResearch.PairedH04SevenLabels
import FQHEResearch.PairedH04Detection
import FQHEResearch.PairedH04Hamiltonian

open scoped BigOperators
namespace FQHEResearch.PairedH04
open MvPolynomial
open FQHEResearch.PairedH01
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA01LocalStatistics
open FQHEResearch.JainA01PhysicalPermutations
open FQHEResearch.JainActualPartial
open FQHEResearch.JainA02GlobalRaise

noncomputable def contactA (k p : ℕ) : H (N k) (flux k p) →ₗ[ℂ] H (N k) (flux k p) :=
  contact (fourTest (k:=k) (p:=p)) (flux k p)

noncomputable def contactB (k p : ℕ) (t : ℂ) :
    H (N k) (flux k p) →ₗ[ℂ] H (N k) (flux k p) :=
  contact (fun s : Seven k p => sevenTest s t) (flux k p)

variable (k p : ℕ) (hp : 0 < p)

theorem A_paired (hk : k % 2 = 0) :
    contactA k p (physical k p hp (pairedState k p hp hk)) = 0 := by
  rw [contactA,w_contact hp]
  intro v
  rw [paired_transport]
  exact four_paired hp v

theorem A_regular (hl : 1 ≤ k) :
    contactA k p (physical k p hp (regular k p hp critical)) ≠ 0 := by
  rw [contactA,Ne,w_contact hp]
  intro h
  obtain ⟨m,hm⟩ := regular_RR k p hp hl
  exact hm (four_implies_RR m hp _ h)

theorem B_regular (t : ℂ) :
    contactB k p t (physical k p hp (regular k p hp (some t))) = 0 := by
  rw [contactB,w_contact hp]
  intro s
  rw [seven_test_eq s hp, seven_regular]

theorem B_paired (hk : k % 2 = 0) (hl : 2 ≤ k) (t : ℂ) :
    contactB k p t (physical k p hp (pairedState k p hp hk)) ≠ 0 := by
  rw [contactB,Ne,w_contact hp]
  intro h
  obtain ⟨s,hs⟩ := seven_paired k p hp hk hl t
  exact hs ((seven_test_eq s hp t _).symm.trans (h s))

include hp in
theorem B_automatic (t : ℂ) (ht : t ≠ 2/3) (g : ℕ → ℝ) (g6 : ℝ)
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6)
    (x : H (N k) (flux k p)) (hx : x ∈ sphereKernel k p (some t) g g6) :
    contactB k p t x = 0 := by
  rw [sphere_eq_map k p hp _ g g6 hg hg6] at hx
  obtain ⟨w,hw,rfl⟩ := hx
  rw [contactB,w_contact hp]
  intro s
  rw [seven_test_eq s hp]
  exact seven_automatic hp s t ht w hw

end FQHEResearch.PairedH04

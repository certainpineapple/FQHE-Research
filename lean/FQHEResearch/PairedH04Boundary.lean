import FQHEResearch.JainSixNativeRank

open Matrix Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.PairedH04
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixCanonicalFrame
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixBlockDependence
open FQHEResearch.JainSixCoefficientFactor
open FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainSixInternalReindex
open FQHEResearch.JainSixCommonSums
open FQHEResearch.JainSixNativeRank
open FQHEResearch.JainElectronicSaturation
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainSlaterFrame
open FQHEResearch.JainSlaterFactor
open FQHEResearch.JainSlaterGroups

variable {n q : ℕ} (hn : 4 ≤ n)

def boundary (u : Bool) : Part n :=
  if u then (⟨2,by omega⟩,true) else (⟨3,by omega⟩,false)

def seventh : Block n false := ⟨boundary hn false, rfl⟩

def switch : Equiv.Perm (Part n) := Equiv.swap (boundary hn false) (boundary hn true)

theorem boundary_ne : boundary hn false ≠ boundary hn true := by
  intro he
  exact Bool.false_ne_true (congrArg Prod.snd he)

theorem switch_frame (i : Fin 6) :
    switch hn (physicalRowFrame hn false i) = physicalRowFrame hn true i := by
  fin_cases i
  all_goals simp [switch, boundary, physicalRowFrame]
  all_goals apply Equiv.swap_apply_of_ne_of_ne <;> simp [Fin.ext_iff]

theorem switch_rows (r : Part n) :
    sixRows S1 (switch hn r) = sixRows S0 r := by
  have he (u : Bool) (a : Part n) :
      sixRows (selectedSet u) a = true ↔ ∃ i, physicalRowFrame hn u i = a := by
    constructor
    · intro h
      obtain ⟨i,hi⟩ := (explicitRowEquiv hn u).surjective ⟨a,h⟩
      exact ⟨i,congrArg Subtype.val hi⟩
    · rintro ⟨i,rfl⟩
      exact physicalRowFrame_mem hn u i
  apply Bool.eq_iff_iff.mpr
  rw [show S1 = selectedSet true from rfl, show S0 = selectedSet false from rfl, he, he]
  exact exists_congr fun i => by rw [← switch_frame, (switch hn).injective.eq_iff]

include hn in
theorem upper_rows (r : Part n) : sixRows S1 r = sixCols r := by
  apply Bool.eq_iff_iff.mpr
  rcases r with ⟨j,b⟩
  cases b <;> simp [sixRows, S1, sortedRowIndex, sixCols] <;> split_ifs <;> omega

include hn in
theorem aligned (u : Bool) : AlignExists n (selectedSet u) := by
  cases u
  · exact ⟨switch hn, fun i => (upper_rows hn _).symm.trans (switch_rows hn i)⟩
  · exact ⟨Equiv.refl _, fun i => (upper_rows hn i).symm⟩

theorem outside_input (b : Fin q → Equiv.Perm (Block n false)) :
    6*q ≤ inputExponent (assembleFamily (fun _ => Equiv.refl _) b) (seventh hn).val := by
  rw [show 6*q = ∑ _ : Fin q, 6 by simp [Nat.mul_comm]]
  apply Finset.sum_le_sum
  intro f _
  have he : assembleFamily (fun _ => Equiv.refl _) b f (seventh hn).val =
      (b f (seventh hn)).val := by
    simp [assembleFamily, JainSixVandermondeFamily.assemble, FQHEResearch.JainSixVandermondeSplit.partition,
      (seventh hn).prop]
  rw [he]
  exact Nat.le_of_not_lt fun hl => by
    have h := (b f (seventh hn)).prop
    simp [sixCols, (exponent_six_iff _).mp hl] at h

end FQHEResearch.PairedH04

import FQHEResearch.JainA09Five
import FQHEResearch.JainA09Pair
import FQHEResearch.JainA02PhysicalH0

/-! Paper I, §27. Recovering the complete lower-body Hamiltonian
from the leading six-body jet at the actual flux. -/

namespace FQHEResearch.JainA09Descent
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA09Width
open FQHEResearch.JainA09Jet
open FQHEResearch.JainA09Budget
open FQHEResearch.JainA09Minimum
open FQHEResearch.JainA09Five
open FQHEResearch.JainA09Pair
open FQHEResearch.JainA08Occupation
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02PhysicalHilbert

variable {N M n p h : ℕ} {f : FluxSpace N M}
variable (s : Shell N M n p h) (hf : SixJet p f.val)

include s hf

theorem three_order : AtLeast 3 (3*p-1) f.val := by
  intro S hs o ho
  by_contra hn
  obtain ⟨r,hr,hm,hd⟩ := first_failure ho hn
  have hb := first_bounds (u:=6*p) ho f hm hd (by
    intro d hne _ i hi
    have he : (insert i S).card = 4 := by rw [Finset.card_insert_of_not_mem hi,hs]
    have hoi : o ∈ insert i S := Finset.mem_insert_of_mem ho
    exact (ideal_iff hoi _ _).mp (four_order s hf _ he _ hoi) d hne)
  have hc := hb.1
  rw [hs] at hc
  apply three s (complement_size hs) hr hc
  intro h5
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (Sᶜ).card by omega)
  exact hb.2 _ (relative_band hi f (five_order s hf _ h5 i hi))

theorem two_order (hstat : Statistics p f.val) : AtLeast 2 (p-1) f.val := by
  apply restore_pair hstat
  intro S hs o ho
  by_contra hn
  obtain ⟨r,hr,hm,hd⟩ := first_failure ho hn
  have hb := first_bounds (u:=3*p-1) ho f hm hd (by
    intro d hne _ i hi
    have he : (insert i S).card = 3 := by rw [Finset.card_insert_of_not_mem hi,hs]
    have hoi : o ∈ insert i S := Finset.mem_insert_of_mem ho
    exact (ideal_iff hoi _ _).mp (three_order s hf _ he _ hoi) d hne)
  have hc := hb.1
  rw [hs] at hc
  exact two s (complement_size hs) hr hc

/-- No assumption of global rotation invariance or of a closed shell.
All physical projectors in H₀ vanish, including for n=4 and h=0. -/
theorem six_jet_H0 (hstat : Statistics p f.val) (g : ℕ → ℝ)
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) :
    H0 p g (physicalEquiv _ _ f) = 0 := by
  rw [H0_relative_iff p g hg]
  intro S hS o ho
  have hs : 2 ≤ S.card ∧ S.card ≤ 5 := (Finset.mem_filter.mp hS).2
  rcases (show S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 by omega) with h|h|h|h
  · rw [h]; exact two_order s hf hstat S h o ho
  · rw [h]; exact three_order s hf S h o ho
  · rw [h]; exact four_order s hf S h o ho
  · rw [h]; exact five_order s hf S h o ho

end FQHEResearch.JainA09Descent

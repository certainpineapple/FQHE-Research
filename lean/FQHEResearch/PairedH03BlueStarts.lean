import FQHEResearch.PairedH03Vanishing
import FQHEResearch.PairedH03BlueRow

/-! The remaining blue rows are the displaced members of triples.
Their two first-order choices point to the collapsed pair, hence may
be summed independently even though the original graph forbids cycles. -/

open Finset Polynomial
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {m n : ℕ} {A B D S : Finset I}
  {F G : ℂ[X]}

variable {z : ℂ[X]} {f : I → ℂ[X]} {U : Finset I}

def FirstRow (z : ℂ[X]) (f : I → ℂ[X]) (U B D : Finset I) (i : I) : Prop :=
  (∀ j ∈ U.erase i, X ∣ blueRow z f U B i j) ∧
  ∃ j ∈ U.erase i, ∃ k ∈ U.erase i, j ∉ D ∧ k ∉ D ∧ j ≠ k ∧
    Starts 1 (blueRow z f U B i j + blueRow z f U B i k) ∧
    ∀ l ∈ U.erase i, l ≠ j → l ≠ k → X^2 ∣ blueRow z f U B i l

theorem bad_choices {E : Finset I} {i l : I} (hi : i ∉ E)
    (hl : X^2 ∣ blueRow z f U B i l)
    (hr : ∀ r ∈ E, FirstRow z f U B D r) :
    X^(E.card+1+1) ∣ ∑ p ∈ (arrows (insert i E) U).filter (fun p => p i = l),
      blueTerm z f U B (insert i E) p := by
  apply Finset.dvd_sum
  intro p hp
  have hg := arrows_iff.mp (mem_filter.mp hp).1
  have h' (r) (he : r ∈ E) : X ∣ blueRow z f U B r (p r) := by
    obtain ⟨h₁,h₂,_⟩ := hg.1 r (mem_insert_of_mem he)
    exact (hr r he).1 _ (mem_erase.mpr ⟨h₂,h₁⟩)
  rw [blueTerm,prod_insert hi,(mem_filter.mp hp).2,show E.card+1+1 = 2+E.card by omega,pow_add]
  apply mul_dvd_mul hl
  rw [show (X:ℂ[X])^E.card = ∏ _ ∈ E, (X:ℂ[X]) by simp]
  apply prod_dvd_prod_of_dvd
  exact h'

theorem blue_starts (h : ∀ i ∈ D, FirstRow z f U B D i) :
    Starts D.card (blue z f U B D) := by
  have aux (E : Finset I) (he : E ⊆ D) : Starts E.card (blue z f U B E) := by
    induction E using Finset.induction_on with
    | empty => rw [card_empty,blue_empty]; exact starts_one
    | @insert i E hi ih =>
      obtain ⟨hiD,hE⟩ := insert_subset_iff.mp he
      obtain ⟨j,hj,k,hk,hj',hk',hne,hs,hbad⟩ := (h i hiD).2
      have hjE : j ∉ E := fun g => hj' (hE g)
      have hkE : k ∉ E := fun g => hk' (hE g)
      have hb := hs.mul (ih hE)
      rw [card_insert_of_not_mem hi]
      rw [add_comm 1] at hb
      apply hb.perturb
      rw [blue_sum _ _ _ _ i,← sum_erase_add _ _ hj,← sum_erase_add _ _
        (mem_erase.mpr ⟨hne.symm,hk⟩),blue_fixed _ _ _ hi hjE hj,blue_fixed _ _ _ hi hkE hk,
        add_mul,show ∀ A B C : ℂ[X], A+B+C-(C+B) = A by intros; ring]
      apply Finset.dvd_sum
      intro l hl
      obtain ⟨hlk,hl⟩ := mem_erase.mp hl
      obtain ⟨hlj,hlu⟩ := mem_erase.mp hl
      exact bad_choices hi (hbad _ hlu hlj hlk) (fun r hr => h r (hE hr))
  exact aux D (Subset.refl _)

end FQHEResearch.PairedH03.Graph

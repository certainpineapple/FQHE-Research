import FQHEResearch.ChargedB09ExteriorMatrix
import Mathlib.Data.Finset.Sort

namespace FQHEResearch.ChargedB09

/-- The ordered physical Slater rows of the genuine exterior set. -/
noncomputable def exteriorPick {k h : ℕ} (S : ExteriorRows k h) :
    Fin 8 → ShellRow k := S.val.orderEmbOfFin S.property.1

theorem exteriorPick_strictMono {k h : ℕ} (S : ExteriorRows k h) :
    StrictMono (exteriorPick S) := (S.val.orderEmbOfFin S.property.1).strictMono

theorem exteriorPick_range {k h : ℕ} (S : ExteriorRows k h) :
    Set.range (exteriorPick S) = (↑S.val : Set (ShellRow k)) :=
  Finset.range_orderEmbOfFin _ _

theorem exteriorPick_mem {k h : ℕ} (S : ExteriorRows k h) (i : Fin 8) :
    exteriorPick S i ∈ S.val := Finset.orderEmbOfFin_mem _ _ _

/-- Replacing an occupied row by an adjacent empty row keeps the
entire eight-row order, so there is no hidden determinant sign. -/
theorem exteriorPick_adjacent {k h : ℕ} (S T : ExteriorRows k h)
    (a b : ShellRow k) (he : exteriorEdge S.val T.val a b)
    (i : Fin 8) (hi : exteriorPick S i = a) :
    exteriorPick T = Function.update (exteriorPick S) i b := by
  obtain ⟨ha,hb,hab,h3,h9,hT⟩ := he
  let f := Function.update (exteriorPick S) i b
  have hf : StrictMono f := by
    intro j l hj
    by_cases hj' : j=i
    · subst j
      have hn : l ≠ i := ne_of_gt hj
      rw [show f i = b by simp [f],show f l = exteriorPick S l by simp [f,hn]]
      have hlt := exteriorPick_strictMono S hj
      rw [hi] at hlt
      have hne : exteriorPick S l ≠ b := fun h => hb (h ▸ exteriorPick_mem S l)
      change b.val < (exteriorPick S l).val
      have hlt' : a.val < (exteriorPick S l).val := hlt
      have hn' : (exteriorPick S l).val ≠ b.val := fun h => hne (Fin.ext h)
      omega
    · by_cases hl' : l=i
      · subst l
        rw [show f j = exteriorPick S j by simp [f,hj'],show f i = b by simp [f]]
        have hlt := exteriorPick_strictMono S hj
        rw [hi] at hlt
        change (exteriorPick S j).val < b.val
        have hlt' : (exteriorPick S j).val < a.val := hlt
        omega
      · simpa [f,hj',hl'] using exteriorPick_strictMono S hj
  apply ((exteriorPick_strictMono T).range_inj hf).mp
  rw [exteriorPick_range,hT]
  ext x
  change x ∈ adjacentMove S.val a b ↔ ∃ j : Fin 8, f j = x
  constructor
  · intro hx
    rw [adjacentMove,Finset.mem_insert] at hx
    rcases hx with hx|hx
    · subst x
      exact ⟨i,by simp [f]⟩
    · obtain ⟨hxa,hxS⟩ := Finset.mem_erase.mp hx
      have hmem : x ∈ Set.range (exteriorPick S) := by rw [exteriorPick_range]; exact hxS
      obtain ⟨j,hj⟩ := hmem
      have hji : j ≠ i := by
        intro h
        subst j
        exact hxa (hj.symm.trans hi)
      exact ⟨j,by simpa [f,hji] using hj⟩
  · rintro ⟨j,hj⟩
    rw [adjacentMove,Finset.mem_insert]
    by_cases hji : j=i
    · subst j
      exact Or.inl (by simpa [f] using hj.symm)
    · have hjs : exteriorPick S j = x := by simpa [f,hji] using hj
      refine Or.inr (Finset.mem_erase.mpr ⟨?_,?_⟩)
      · intro hxa
        apply hji
        exact (exteriorPick_strictMono S).injective (hjs.trans (hxa.trans hi.symm))
      · exact hjs ▸ exteriorPick_mem S j

end FQHEResearch.ChargedB09

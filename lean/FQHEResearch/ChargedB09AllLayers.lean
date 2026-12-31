import FQHEResearch.ChargedB09Units0
import FQHEResearch.ChargedB09Units1
import FQHEResearch.ChargedB09Units2
import FQHEResearch.ChargedB09Units3
import FQHEResearch.ChargedB09Units4
import FQHEResearch.ChargedB09Layers

/-! Every one-particle map occurs in the shell span through level
14. The matrix units have explicit integer expansions on their own
angular diagonals. -/

namespace FQHEResearch.ChargedB09

theorem unit_from_chunk {a : ℕ} {g : ℕ → ℕ → Factors}
    (h : (List.range' a 3).all (fun s => (List.range 18).all (fun j =>
      agrees (unit s j) (shells 14 ((j:ℤ)-s)) (g s j))) = true)
    (s : Fin 15) (j : Fin 18) (hs : a ≤ s.val ∧ s.val < a+3) :
    Promotion.unitRow (P:=14) (m:=3) s j ∈ layers 14 := by
  have hm : s.val ∈ List.range' a 3 := List.mem_range'.mpr
    ⟨s.val-a,by omega,by omega⟩
  have he := List.all_eq_true.mp h s.val hm
  rw [← unit_eq]
  exact agrees_mem (List.all_eq_true.mp he j.val (List.mem_range.mpr j.isLt)) _
    (shell_mem _ le_rfl)

theorem units_mem (s : Fin 15) (j : Fin 18) :
    Promotion.unitRow (P:=14) (m:=3) s j ∈ layers 14 := by
  by_cases h : s.val < 3
  · exact unit_from_chunk units_checked0 s j (by omega)
  by_cases h' : s.val < 6
  · exact unit_from_chunk units_checked1 s j (by omega)
  by_cases h'' : s.val < 9
  · exact unit_from_chunk units_checked2 s j (by omega)
  by_cases h''' : s.val < 12
  · exact unit_from_chunk units_checked3 s j (by omega)
  exact unit_from_chunk units_checked4 s j (by omega)

theorem layers_full : layers 14 = ⊤ := by
  refine top_unique fun R _ => ?_
  have he : R = ∑ k, ∑ j, R k j • Promotion.unitRow (P:=14) (m:=3) k j := by
    funext i t
    simp [Finset.sum_apply,Promotion.unitRow,ite_and]
  rw [he]
  exact Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (units_mem k j)

end FQHEResearch.ChargedB09

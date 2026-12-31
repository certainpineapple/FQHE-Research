import FQHEResearch.JainK01Witness
import FQHEResearch.JainK01Nine

/-! The smallest filled shell. Its lexicographic ordering has opposite
sign to the increasing-displacement ordering in Appendix A2. -/

namespace FQHEResearch.JainK01Small
open FQHEResearch
open JainK01Rows JainK01Witness JainK01Expansion JainK01Projection
open JainK01Exact JainK01Numbers JainK01Integer JainK01Nine

variable {N n : ℕ}

def lexShell (h : N+1 = 3*n) : Shell N n where
  toFun i := (⟨i.val / 3,by omega⟩, ⟨i.val % 3,by omega⟩)
  invFun ar := ⟨3*ar.1.val + ar.2.val,by omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv ar := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

theorem lexRow (M : ℕ) (h : N+1 = 3*n) :
    castRow (projectedZ M) ∘ (Fin.val : Fin (N+1) → ℕ) = shellRow M ∘ lexShell h := by
  funext i
  rw [Function.comp_apply,cast_projected]
  rfl

theorem nine_coeff :
    triple (shellRow 16 ∘ lexShell (N:=8) (n:=3) rfl) Fin.val Fin.val
      (select nine 9) = -16723648428182784 := by
  have h := contract_eq (projectedZ 16) nine (List.range 9) (List.range 9) (List.range 9)
  rw [nine_value,show nine.length = 9 from rfl,select_range,lexRow 16 (N:=8) (n:=3) rfl] at h
  norm_num at h
  exact h.symm

theorem wave_three (s : Shell 8 3) : wave s 2 ≠ 0 := by
  apply wave_ne s (lexShell rfl) (by decide) (select nine 9)
  change triple (shellRow 16 ∘ _) _ _ _ ≠ 0
  rw [nine_coeff]
  norm_num

end FQHEResearch.JainK01Small

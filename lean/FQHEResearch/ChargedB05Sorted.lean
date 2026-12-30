import FQHEResearch.ChargedB05Order

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows Function

variable {p m q : ℕ}

/-- In increasing level and orbital order, A leaves U_{m+1}, U_{m+2}
empty. B skips e_{m-1} and U_{m+2}. D skips U_m and U_{m+2}. -/
noncomputable def rowsA (p m q : ℕ) := blockRows q m m (ratio (p*q) m)
noncomputable def rowsB (p m q : ℕ) := blockRows q m (m-1) (ratio (p*q) m)
noncomputable def rowsD (p m q : ℕ) (i : Fin (q+1)) : Row :=
  if i.val ≤ m then e i.val else
    second (ratio (p*q) m) (if i.val = 2*m+1 then m+1 else i.val-m-1)

private theorem remove_slot (p : ℕ) (hm : 1 ≤ m) (hq : q = 2*m+1)
    (k t : Fin (q+1)) (hk : k.val=m-1) (ht : t.val=2*m) :
    rowsD p m q ∘ k.cycleRange.symm =
      update (rowsB p m q) t (e (m-1)) ∘ t.cycleRange.symm := by
  funext i
  simp only [comp_apply]
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cycleRange_symm_zero,Fin.cycleRange_symm_zero,update_self]
    simp [rowsD,hk]
  | succ i =>
    rw [Fin.cycleRange_symm_succ,Fin.cycleRange_symm_succ,
      update_of_ne (Fin.succAbove_ne _ _)]
    have hcast : i.castSucc.val = i.val := rfl
    by_cases h : i.val < m-1
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by omega),
        Fin.succAbove_of_castSucc_lt _ _ (by omega)]
      simp [rowsD,rowsB,blockRows,h,show i.val ≤ m by omega]
    rw [Fin.succAbove_of_le_castSucc _ _ (by omega)]
    by_cases g : i.val < 2*m
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by omega)]
      simp only [rowsD,rowsB,blockRows,Fin.val_succ,Fin.coe_castSucc,if_neg h]
      split_ifs <;> first | rfl | (congr 1; omega)
    rw [Fin.succAbove_of_le_castSucc _ _ (by omega)]
    simp only [rowsD,rowsB,blockRows,Fin.val_succ]
    split_ifs <;> first | rfl | (congr 1; omega)

theorem ordered_correction (p : ℕ) (hm : 1 ≤ m) (hq : q = 2*m+1)
    (t : Fin (q+1)) (ht : t.val=2*m) :
    coherent p m (update (rowsB p m q) t (e (m-1))) =
      (-1:ℂ)^(m-1) • coherent p m (rowsD p m q) := by
  let k : Fin (q+1) := ⟨m-1,by omega⟩
  have h := remove_slot p hm hq k t rfl ht
  have he := congrArg (coherent p m) h
  have hx (R : Fin (q+1) → Row) (i : Fin (q+1)) :
      coherent p m (R ∘ i.cycleRange.symm) = (-1:ℂ)^i.val • coherent p m R := by
    rw [coherent_perm,Equiv.Perm.sign_symm,Fin.sign_cycleRange]
    simp
  rw [hx,hx,ht,pow_mul,show (-1:ℂ)^2=1 by norm_num,one_pow,one_smul] at he
  exact he.symm

end FQHEResearch.Exciton

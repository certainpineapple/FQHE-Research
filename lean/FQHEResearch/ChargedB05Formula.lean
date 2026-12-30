import FQHEResearch.ChargedB05Sorted

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows Function

variable {p q m : ℕ}

noncomputable def firstExciton (p m q : ℕ) := coherent p m (rowsA p m q)

noncomputable def secondExciton (p m q : ℕ) :=
  coherent p m (rowsB p m q) +
    ((-1:ℂ)^m * eta (p*q) m) • coherent p m (rowsD p m q)

theorem first_formula (p : ℕ) (h : q = m+(m+1)) :
    firstExciton p m q =
      (-1:ℂ)^m • coherent p m (input m (auxRatio (p*q) m) (slots h)) := by
  rw [firstExciton,rowsA,←block_order _ _ h,coherent_cycle,
    coherent_A p m (slots h) (by omega) _ (auxRatio (p*q) m)]

/-- In B.15 the relative sign includes restoring the level order in D.
The overall phase comes from moving the common e_m out of slot zero. -/
theorem second_formula (p : ℕ) (hm : 1 ≤ m) (h : q = (m-1)+(m+2)) :
    secondExciton p m q =
      (-1:ℂ)^(m-1) • coherent p m (input m (auxRatio (p*q) m) (slots h)) := by
  let k : Fin (q+1) := ⟨m-1,by omega⟩
  let t := special (slots h)
  have ht : t.val = 2*m := by
    simp only [t,special,Fin.val_succ,slots_right]
    omega
  let R := input m (ratio (p*q) m) (slots h)
  have he : R ∘ k.cycleRange = rowsB p m q := block_order _ _ h
  have hkt : k.cycleRange.symm t = t := by
    apply k.cycleRange.injective
    rw [Equiv.apply_symm_apply,Fin.cycleRange_of_gt (by change m-1 < t.val; omega)]
  have hr : (-1:ℂ)^(m-1) * (-1) = (-1:ℂ)^m := by
    rw [←pow_succ,Nat.sub_add_cancel hm]
  have hx := coherent_B_ordered p m hm (slots h)
  change _ = coherent p m R + _ • coherent p m (update R t _) at hx
  rw [secondExciton,hx,smul_add,smul_comm ((-1:ℂ)^(m-1)) (-eta (p*q) m),
    ←coherent_cycle p m R k,←coherent_cycle p m (update R t _) k,
    update_comp_perm,hkt,he,ordered_correction p hm (by omega) t ht,smul_smul,
    ←hr,show -eta (p*q) m * (-1:ℂ)^(m-1) =
      (-1:ℂ)^(m-1) * -1 * eta (p*q) m by ring]

end FQHEResearch.Exciton

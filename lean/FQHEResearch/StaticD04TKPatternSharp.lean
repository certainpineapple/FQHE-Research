import FQHEResearch.StaticD04TKPhysicalRowBounds

/-! Sum the two exact p=2 physical channels on a fixed spectator
pattern. The double and anti rows share one F11 band; count it
with coefficient 1+4=5, not as independent mass. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD01 MvPolynomial
open scoped StaticD04
noncomputable section
variable {s : ℕ}

def tkWindowMass (i j : Fin s) (f : P s) : ℝ :=
  ‖slotWindow j 4 (pairChart i j f)‖^2

theorem tk_window_mass_bands (i j : Fin s) (f : P s) :
    tkWindowMass i j f =
      tkBandMass i j 0 f+tkBandMass i j 1 f+tkBandMass i j 2 f+
      tkBandMass i j 3 f+tkBandMass i j 4 f := by
  rw [tkWindowMass,← slot_band_sum_norm]
  norm_num [Finset.sum_range_succ,tkBandMass]

theorem tk_pattern_sharp {i j : Fin s} (hne : i≠j) (F : Wave s) (b : Pattern s) :
    actualJetEnergy i j F b 1 0+actualJetEnergy i j F b 0 1≤
      9*(tkWindowMass i j (F (setPair i j b false false))+
        tkWindowMass i j (F (setPair i j b false true))+
        tkWindowMass i j (F (setPair i j b true false))+
        tkWindowMass i j (F (setPair i j b true true))) := by
  rw [tk_hol_rows hne,tk_anti_rows hne,tk_double_mass hne]
  have hG := tk_ground_bound hne F b
  have hP := tk_plus_bound hne F b
  have hA := tk_anti_bound hne F b
  simp only [tk_window_mass_bands]
  have h (r : ℕ) (a c : Bool) := tk_band_nonneg i j r (F (setPair i j b a c))
  linarith [h 0 false false,h 2 false false,h 3 false false,h 4 false false,
    h 0 false true,h 1 false true,h 3 false true,h 4 false true,
    h 0 true false,h 1 true false,h 3 true false,h 4 true false,
    h 0 true true,h 1 true true,h 2 true true,h 4 true true]

theorem tk_order_sum (K : ℕ → ℕ → ℝ) :
    (∑ o : Order 2,if (o.val.1.val+o.val.2.val+1)%2=2%2 then
      K o.val.1.val o.val.2.val else 0)=K 1 0+K 0 1 := by
  classical
  let P (e : Fin 2 × Fin 2) := e.1.val+e.2.val<2
  have he := Finset.sum_subtype (p := P) (F := inferInstanceAs (Fintype (Order 2)))
    (Finset.univ.filter P) (by simp) (fun e => if (e.1.val+e.2.val+1)%2=2%2
      then K e.1.val e.2.val else 0)
  rw [← he,Finset.sum_filter,Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two,P,Nat.mod_eq_of_lt]
  ring

end
end FQHEResearch.StaticD05

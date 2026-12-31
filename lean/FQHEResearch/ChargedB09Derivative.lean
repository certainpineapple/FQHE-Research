import FQHEResearch.ChargedB09Step

/-! Transfer the actual global raising equation to the sparse integer
rows of the electronic minor. -/

open MvPolynomial
namespace FQHEResearch.ChargedB09.Electronic
open JainA02RelativeIdeal JainA02FluxBasis JainA08Occupation
open JainA02GlobalRaise JainA02CenteredCoordinates

private def summand (a : ℕ → ℕ) (i : ℕ) : Option (ℕ × ℕ) :=
  if a i+1 < limit a i then some (label a + (1 <<< a i), a i+1) else none

private noncomputable def action (x : ℕ → ℂ) (a : ℕ → ℕ) (i : ℕ) : ℂ :=
  if a i+1 < limit a i then ((a i+1 : ℕ) : ℂ) * x (label a + (1 <<< a i)) else 0

theorem sum_action (x : ℕ → ℂ) (a : ℕ → ℕ) :
    ChargedB06.eval x (derivative a) = ∑ i : Fin 8, action x a i := by
  have he (l : List ℕ) :
      ChargedB06.eval x (l.filterMap (summand a)) = (l.map (action x a)).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.filterMap_cons,List.map_cons,List.sum_cons,← ih]
      by_cases hi : a i + 1 < limit a i <;> simp [summand,action,hi,ChargedB06.eval]
  rw [← Fin.sum_ofFn]
  exact he (List.range 8)

theorem derivative_coord {v : P 7} (hs : Statistics 2 v) (hf : v ∈ FluxSpace 7 17)
    (hr : globalRaise v = 0) (a : ℕ → ℕ) (ha : good a = true) :
    ChargedB06.eval (coord v) (derivative a) = 0 := by
  have hg : ∑ i, chargedPartial i v = 0 := by
    simpa only [globalRaise,clusterRaise,vectorField,pow_zero,one_mul] using hr
  let d := Finsupp.equivFunOnFinite.symm (tuple a)
  have he := congrArg (MvPolynomial.coeff d) hg
  rw [coeff_sum,coeff_zero] at he
  rw [sum_action,← he]
  apply Finset.sum_congr rfl
  intro i _
  have hd : Finsupp.single i 1 + d = Finsupp.equivFunOnFinite.symm (inc a i) := by
    ext j
    change _ = inc a i j
    by_cases hi : j = i
    · subst j
      rw [Finsupp.add_apply,Finsupp.single_eq_same,inc,Function.update_self,Nat.add_comm]
      rfl
    rw [Finsupp.add_apply,Finsupp.single_eq_of_ne (Ne.symm hi),zero_add,inc,
      Function.update_of_ne hi]
    rfl
  rw [ChargedB06.derivative_coeff,hd]
  change action _ _ _ = ((a i+1 : ℕ) : ℂ) * atTuple v (inc a i)
  unfold action
  split
  · next hi =>
    have hc : code (inc a i) = label a + (1 <<< a i) := code_step (tuple a) i
    rw [← hc,read_code _ (inc_strict ha i hi)]
  · next hi => rw [inc_zero hs hf ha i hi,mul_zero]

end FQHEResearch.ChargedB09.Electronic

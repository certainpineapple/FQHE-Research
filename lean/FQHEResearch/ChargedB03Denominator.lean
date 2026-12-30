import FQHEResearch.ChargedB03Top

/-! Pairwise divisibility with the sum of the two occupancies
suffices to clear the entire denominator in B.23. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02Eq15Product JainA02Eq14Factors JainA02CompactEq14 JainA02Eq14Symmetry

variable {k s : ℕ}

abbrev occ (a : Fin s → Fin k) := marks a Finset.univ

noncomputable def gap (e : CenterEdge k) : Centers k := X e.val.2 - X e.val.1

def incident (e : CenterEdge k) (i : Fin k) :=
  if i = e.val.1 ∨ i = e.val.2 then 1 else 0

theorem edge_ne (e : CenterEdge k) : e.val.1 ≠ e.val.2 :=
  fun h => Nat.ne_of_lt e.prop (congrArg Fin.val h)

theorem weight_edges (i : Fin k) :
    weight i ∣ ∏ e : CenterEdge k, gap e ^ incident e i := by
  apply nodes_dvd (Finset.not_mem_erase _ _)
  intro j hj
  have hji := (Finset.mem_erase.mp hj).1
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (sortedEdge j i hji))
  unfold sortedEdge
  split <;> simp [incident,gap,collapseAny,Ne.symm hji,hji]

theorem incident_sum (e : CenterEdge k) (a : Fin s → Fin k) :
    ∑ t, incident e (a t) = occ a e.val.1 + occ a e.val.2 := by
  simp only [occ,marks,Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : a t = e.val.1
  · simp [incident,h,edge_ne]
  simp [incident,h]

theorem denom_dvd (a : Fin s → Fin k) {P : Centers k}
    (hd : ∀ i j, i ≠ j → (X i - X j)^(occ a i + occ a j) ∣ P) :
    denom a ∣ P := by
  apply dvd_trans (Finset.prod_dvd_prod_of_dvd (fun t => weight (a t))
    (fun t => ∏ e : CenterEdge k, gap e ^ incident e (a t)) (fun t _ => weight_edges (a t)))
  rw [Finset.prod_comm]
  simp_rw [Finset.prod_pow_eq_pow_sum,incident_sum]
  apply variable_prime_powers Finset.univ gap
  · exact fun e _ => generic_diff_prime _ _ (edge_ne e)
  · intro e _ f _ hne
    apply generic_distinct_not_dvd _ _ _ _ (edge_ne e) (edge_ne f)
    · exact fun h => hne (Subtype.ext (Prod.ext h.1 h.2))
    · rintro ⟨h1,h2⟩
      have he := e.prop
      rw [h1,h2] at he
      exact Nat.lt_asymm he f.prop
  · intro e _
    rw [add_comm]
    exact hd _ _ (edge_ne e).symm

end FQHEResearch.SingleHole

import FQHEResearch.ChargedB05Promotion

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows Function

variable {D m q p : ℕ}

noncomputable def head (r : Row) (T : Fin q → Row) : Fin (q+1) → Row := Fin.cons r T

@[simp] theorem head_zero (r : Row) (T : Fin q → Row) : head r T 0 = r := Fin.cons_zero _ _
@[simp] theorem head_succ (r : Row) (T : Fin q → Row) (i : Fin q) :
    head r T i.succ = T i := Fin.cons_succ _ _ _

theorem update_head (r d : Row) (T : Fin q → Row) :
    update (head r T) 0 d = head d T := by
  funext i
  cases i using Fin.cases <;> simp

theorem update_tail (r d : Row) (T : Fin q → Row) (i : Fin q) :
    update (head r T) i.succ d = head r (update T i d) := by
  funext j
  cases j using Fin.cases with
  | zero => rw [update_of_ne (Ne.symm (Fin.succ_ne_zero i)),head_zero,head_zero]
  | succ j =>
    by_cases h : j=i
    · subst j
      simp
    · simp [h]

theorem head_low {r : Row} {T : Fin q → Row}
    (hr : r ∈ Shell p m q) (ht : ∀ i,T i ∈ Shell p m q) :
    ∀ i, head r T i ∈ Shell p m q := by
  intro i
  cases i using Fin.cases <;> simp [hr,ht]

theorem update_low {T : Fin q → Row} {r : Row} (i : Fin q)
    (hT : ∀ j,T j ∈ Shell p m q) (hr : r ∈ Shell p m q) :
    ∀ j, update T i r j ∈ Shell p m q := by
  intro j
  by_cases h : j=i
  · subst j
    simpa using hr
  · simpa [h] using hT j

noncomputable def shift (T : Fin q → Row) (i : Fin q) := update T i (z (T i))

noncomputable def rho (p : ℕ) (r : Row) (T : Fin q → Row) :=
  ∑ i, localDet p (head r (shift T i))

noncomputable def both (p : ℕ) (r : Row) (T : Fin q → Row) :=
  ∑ i : Fin q, ∑ j : Fin q, if i=j then (0 : P q)
    else localDet p (head r (update (shift T i) j (z (T j))))

theorem pair_head (m : ℕ) (T : Fin q → Row) (j : Fin q) :
    pair (head (e m) T) 0 j.succ = head (a m) (shift T j) := by
  simp [pair,update_head,update_tail,z_e,shift]

theorem pair_tail (m : ℕ) (T : Fin q → Row) (i : Fin q) :
    pair (head (e m) T) i.succ 0 = head (a m) (shift T i) := by
  simp [pair,update_head,update_tail,z_e,shift]

theorem pair_split (p m : ℕ) (T : Fin q → Row) :
    pairDet p (head (e m) T) = rho p (a m) T + rho p (a m) T + both p (e m) T := by
  rw [pairDet,Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ,if_true,Fin.succ_ne_zero,ne_eq,not_false_eq_true,
    Ne.symm (Fin.succ_ne_zero _),if_false,pair_head,pair_tail,zero_add,Fin.succ_inj,
    Finset.sum_add_distrib,←add_assoc]
  simp [pair,update_tail,rho,shift,both,Finset.sum_add_distrib,add_assoc]

theorem both_low (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (T : Fin q → Row)
    (ht : ∀ i,InK (p*q) m (T i)) : both p (e m) T ∈ ordinary p m q := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  split
  · exact Submodule.zero_mem _
  · exact ordinary_mem hp hm _ (head_low (e_low _ le_rfl)
      (update_low _ (update_low _ (fun k=>(ht k).low) (ht i).z_low) (ht j).z_low))

end FQHEResearch.Exciton

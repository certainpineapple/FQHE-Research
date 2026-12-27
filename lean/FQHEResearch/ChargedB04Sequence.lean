import FQHEResearch.ChargedB04Slot

namespace FQHEResearch.SingleQP
open Polynomial PowerQP

variable {q : ℕ}

noncomputable def run (D : Fin (q+1) → Row) (l : List (Fin (q+1))) :
    Poly q →ₗ[ℂ] Poly q :=
  chargedQPSecondRowsLinear Prod.fst (fun r=>r.2.1) (fun r=>r.2.2) D l

theorem run_cons (D : Fin (q+1) → Row) (i : Fin (q+1))
    (l : List (Fin (q+1))) (H : Poly q) :
    run D (i::l) H = slot i (D i) (run D l H) := rfl

theorem run_agree (D E : Fin (q+1) → Row) (l : List (Fin (q+1)))
    (he : ∀ i∈l, D i = E i) (H : Poly q) : run D l H = run E l H := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [run_cons,run_cons,he i (by simp),ih (fun j hj=>he j (by simp [hj]))]

theorem run_commute (D : Fin (q+1) → Row) (l : List (Fin (q+1)))
    (i : Fin (q+1)) (hi : i ∉ l) (e : Row) (H : Poly q) :
    run D l (slot i e H) = slot i e (run D l H) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at hi
    rw [run_cons,run_cons,ih hi.2]
    exact chargedSecondRowAt_commute j i (Ne.symm hi.1) _ _ _ _ _ _ _

noncomputable def full (D : Fin (q+1) → Row) : Poly q →ₗ[ℂ] Poly q :=
  run D (List.finRange (q+1))

theorem full_split (D : Fin (q+1) → Row) (i : Fin (q+1)) (H : Poly q) :
    full D H = slot i (D i) (run D ((List.finRange (q+1)).erase i) H) :=
  chargedQPSecondRowsApply_perm Prod.fst (fun r : Row=>r.2.1) (fun r=>r.2.2) D
    (List.perm_cons_erase (by simp : i ∈ List.finRange (q+1))) H

theorem full_update (D : Fin (q+1) → Row) (i : Fin (q+1)) (d : Row) (H : Poly q) :
    full (Function.update D i d) H = slot i d (run D ((List.finRange (q+1)).erase i) H) := by
  rw [full_split _ i,Function.update_self]
  congr 1
  apply run_agree
  intro j hj
  apply Function.update_of_ne
  intro he
  subst j
  exact (List.nodup_finRange _).not_mem_erase hj

theorem full_electron (a : Axis) (P m : ℕ) (D : Fin (q+1) → Row) (H : Poly q) :
    electron a (P+m) (full D H) =
    (∑ i, full (Function.update D i (rotate a P m (D i))) H) + full D (electron a P H) := by
  rw [electron_apply,electron_apply,map_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [full_update,full_split _ i,full_split _ i,slot_comm,
    run_commute _ _ _ (List.nodup_finRange _).not_mem_erase]

end FQHEResearch.SingleQP

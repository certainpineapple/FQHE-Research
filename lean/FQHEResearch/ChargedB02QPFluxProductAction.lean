import FQHEResearch.ChargedB02QPFluxLiftDegree
import FQHEResearch.ChargedB02QPTrimerPairGlobalChain

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedQPRowAction (A B C H : ℂ[X]) : ℂ[X] :=
  A*H+B*H.derivative+C*H.derivative.derivative

theorem chargedQPSecondRowAt_lift {q : ℕ} (i : Fin (q+1)) (A B C H : ℂ[X]) :
    chargedSecondRowAt i A B C (chargedLiftRow i H)=chargedLiftRow i (chargedQPRowAction A B C H) := by
  simp only [chargedSecondRowAt,chargedRowAt,chargedPartial_lift_same,chargedQPRowAction]
  simp only [chargedLiftRow,Polynomial.eval₂_add,Polynomial.eval₂_mul]

theorem chargedQP_partial_lifts_off {q : ℕ} (i : Fin (q+1))
    (S : Finset (Fin (q+1))) (hi : i∉S) (p : Fin (q+1)→ℂ[X]) :
    chargedPartial i (∏ j∈S,chargedLiftRow j (p j))=0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using chargedPartial_C i 1
  | @insert j S hj ih =>
    have hne : j≠i := fun e=>hi (e ▸ Finset.mem_insert_self j S)
    have hi' : i∉S := fun hm=>hi (Finset.mem_insert_of_mem hm)
    rw [Finset.prod_insert hj,chargedPartial_mul,chargedPartial_lift_other i j hne,ih hi']
    ring

theorem chargedQPSecondRowAt_lifts {q : ℕ} (i : Fin (q+1)) (A B C : ℂ[X])
    (p : Fin (q+1)→ℂ[X]) :
    chargedSecondRowAt i A B C (∏ j : Fin (q+1),chargedLiftRow j (p j))=
      ∏ j : Fin (q+1),chargedLiftRow j (Function.update p i (chargedQPRowAction A B C (p i)) j) := by
  classical
  let H : MvPolynomial (Fin (q+1)) ℂ := ∏ j∈Finset.univ.erase i,chargedLiftRow j (p j)
  have hH : chargedPartial i H=0 := chargedQP_partial_lifts_off i _ (by simp) p
  have he : (∏ j : Fin (q+1),chargedLiftRow j (p j))=H*chargedLiftRow i (p i) := by
    rw [←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    dsimp only [H]
    ring
  rw [he,chargedSecondRowAt_mul_independent i A B C H _ hH,chargedQPSecondRowAt_lift]
  rw [←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),Function.update_self]
  have hp : (∏ j∈Finset.univ.erase i,
      chargedLiftRow j (Function.update p i (chargedQPRowAction A B C (p i)) j))=H := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hp]
  ring

theorem chargedQPSecondRowsApply_lifts {I : Type*} {q : ℕ}
    (A B C : I→ℂ[X]) (r : Fin (q+1)→I) (l : List (Fin (q+1)))
    (hn : l.Nodup) (p : Fin (q+1)→ℂ[X]) :
    chargedQPSecondRowsApply A B C r l (∏ j : Fin (q+1),chargedLiftRow j (p j))=
      ∏ j : Fin (q+1),chargedLiftRow j
        (if j∈l.toFinset then chargedQPRowAction (A (r j)) (B (r j)) (C (r j)) (p j) else p j) := by
  classical
  induction l with
  | nil => simp [chargedQPSecondRowsApply]
  | cons i l ih =>
    have hi : i∉l.toFinset := by simpa using (List.nodup_cons.mp hn).1
    rw [chargedQPSecondRowsApply,ih (List.nodup_cons.mp hn).2,chargedQPSecondRowAt_lifts]
    have he : Function.update
        (fun j : Fin (q+1)=>if j∈l.toFinset then chargedQPRowAction (A (r j)) (B (r j)) (C (r j)) (p j) else p j)
        i (chargedQPRowAction (A (r i)) (B (r i)) (C (r i))
          (if i∈l.toFinset then chargedQPRowAction (A (r i)) (B (r i)) (C (r i)) (p i) else p i)) =
      fun j=>if j∈(i::l).toFinset then chargedQPRowAction (A (r j)) (B (r j)) (C (r j)) (p j) else p j := by
      funext j
      by_cases h : j=i
      · subst j; simp [hi]
      · simp [Function.update_of_ne h,h,List.toFinset_cons]
    rw [he]

end FQHEResearch

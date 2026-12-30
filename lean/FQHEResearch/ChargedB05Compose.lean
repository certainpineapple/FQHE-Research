import FQHEResearch.ChargedB05Jastrow
import FQHEResearch.JainA05RowProducts

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows JainA02OperatorDeterminant JainA05RowSweep Function
open SingleQP hiding Row

variable {q : ℕ}

noncomputable def lift (r : Row) : SingleQP.Row := (r.1,r.2,0)

noncomputable def compose (r d : Row) : SingleQP.Row :=
  (r.1*d.1 + r.2*d.1.derivative,r.1*d.2+r.2*d.1+r.2*d.2.derivative,r.2*d.2)

theorem slot_lift (i : Fin (q+1)) (r : Row) (f : P q) :
    slot i (lift r) f = localRow r i f := by
  rw [slot_apply,lift,chargedSecondRowAt_zero_C]
  rfl

theorem slot_compose (i : Fin (q+1)) (r d : Row) (f : P q) :
    slot i (compose r d) f = slot i (lift r) (slot i (lift d) f) := by
  rw [slot_lift,slot_lift]
  simp only [localRow_apply,slot_apply,compose,chargedSecondRowAt,chargedRowAt,
    chargedLiftRow_add,chargedLiftRow_mul,chargedPartial_add,chargedPartial_mul,
    chargedPartial_lift_same]
  ring

theorem run_lift (R : Fin (q+1) → Row) (l : List (Fin (q+1))) (f : P q) :
    run (lift ∘ R) l f = sweep (fun i => localRow (R i) i) l f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [run_cons,ih,sweep,Function.comp_apply,slot_lift]

theorem full_lift (R : Fin (q+1) → Row) (f : P q) :
    full (lift ∘ R) f = sweepRows f R := run_lift R _ f

theorem alt_lift (p : ℕ) (R : Fin (q+1) → Row) :
    alt (lift ∘ R) (chargedVandermonde^p) = localDet p R := by
  unfold alt localDet operatorDet
  apply Finset.sum_congr rfl
  intro σ _
  rw [Function.comp_assoc,full_lift]
  rfl

theorem update_comp_perm {I : Type*} [DecidableEq I] {V : Type*}
    (R : I → V) (i : I) (d : V) (σ : Equiv.Perm I) :
    update R i d ∘ σ = update (R ∘ σ) (σ.symm i) d := by
  funext j
  by_cases h : j = σ.symm i
  · subst j
    rw [comp_apply,Equiv.apply_symm_apply,update_self,update_self]
  · have hh : σ j ≠ i := fun he=>h (σ.eq_symm_apply.mpr he)
    simp [update_of_ne,h,hh]

theorem update_post {I : Type*} [DecidableEq I] {V W : Type*}
    (F : V → W) (R : I → V) (i : I) (d : V) :
    update (F ∘ R) i (F d) = F ∘ update R i d := by
  funext j
  by_cases h : j=i
  · subst j
    rw [update_self,comp_apply,update_self]
  · rw [update_of_ne h,comp_apply,comp_apply,update_of_ne h]

theorem full_compose (R : Fin (q+1) → Row) (i : Fin (q+1)) (d : Row) (f : P q) :
    full (update (lift ∘ R) i (compose (R i) d)) f =
      full (lift ∘ R) (localRow d i f) := by
  rw [full_update,slot_compose,←slot_lift,full_split _ i,
    run_commute _ _ _ (List.nodup_finRange _).not_mem_erase]
  rfl

theorem replace_lift (p : ℕ) (R : Fin (q+1) → Row) (i : Fin (q+1)) (r : Row) :
    replaceRow (lift ∘ R) i (chargedVandermonde^p) (lift r) =
      localDet p (update R i r) := by
  change alt (update (lift ∘ R) i (lift r)) _ = _
  rw [update_post,alt_lift]

end FQHEResearch.Exciton

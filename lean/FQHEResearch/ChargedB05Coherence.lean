import FQHEResearch.ChargedB05Head

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows Function
open SingleQP hiding Row

variable {p m q : ℕ}

/-- The B05 coherent promotion, in the polynomial normalization B.12.
One occupied row is replaced, keeping its position in the wedge. -/
noncomputable def coherent (p m : ℕ) (R : Fin (q+1) → Row) :=
  ∑ i, replaceRow (lift ∘ R) i (chargedVandermonde^p) (promote (p*q) m (R i))

/-- The C.2 representative on the higher-flux two-level image. -/
noncomputable def theta (p m : ℕ) (T : Fin q → Row) :=
  localDet p (head (b (p*q) m) T) + (p:ℂ) • rho p (a m) T

noncomputable def corrections (p m : ℕ) (T : Fin q → Row) :=
  ∑ i,localDet p (head (e m) (update T i (corrected (p*q) m (T i))))

theorem corrections_mem (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (hm' : 1 ≤ m)
    (T : Fin q → Row) (ht : ∀ i,InK (p*q) m (T i)) :
    corrections p m T ∈ ordinary p m q := by
  have hd : 1 ≤ p*q := Nat.mul_pos hp (by omega)
  apply Submodule.sum_mem
  intro i _
  exact ordinary_mem hp hm _ (head_low (e_low _ le_rfl)
    (update_low _ (fun j=>(ht j).low) ((ht i).corrected_low hd hm')))

private theorem corrected_head (p m : ℕ) :
    corrected (p*q) m (e m) = b (p*q) m := by
  have he := corrected_eq (p*q) m (e m)
  rw [compose_e,promote_e,add_zero] at he
  exact Prod.ext (congrArg (fun d : SingleQP.Row => d.1) he) (congrArg (fun d => d.2.1) he)

theorem coherent_exact (p m : ℕ) (T : Fin q → Row) :
    coherent p m (head (e m) T) = theta p m T +
      (corrections p m T + (p/2:ℂ) • both p (e m) T) := by
  let R := head (e m) T
  let L (i : Fin (q+1)) := replaceRow (lift ∘ R) i (chargedVandermonde^p)
  have he :
      (∑ i,L i (compose (R i) (S (p*q)))) + coherent p m R =
        localDet p (head (b (p*q) m) T) + corrections p m T := by
    unfold coherent
    rw [←Finset.sum_add_distrib]
    have h (i : Fin (q+1)) :
        L i (compose (R i) (S (p*q))) + L i (promote (p*q) m (R i)) =
          localDet p (update R i (corrected (p*q) m (R i))) := by
      rw [←map_add,←corrected_eq]
      exact replace_lift _ _ _ _
    change (∑ i, (L i (compose (R i) (S (p*q))) + L i (promote (p*q) m (R i)))) = _
    simp only [h,Fin.sum_univ_succ,R,head_zero,head_succ,corrected_head,update_head,update_tail,
      corrections]
  have hu :
      (∑ i,L i (compose (R i) (S (p*q)))) + (p/2:ℂ) • pairDet p R = 0 := insertion p R
  rw [eq_neg_of_add_eq_zero_left hu] at he
  unfold R at he
  rw [pair_split] at he
  have hs (x : P q) : (p/2:ℂ) • x + (p/2:ℂ) • x = (p:ℂ) • x := by
    rw [←add_smul,add_halves]
  rw [smul_add,smul_add,hs] at he
  unfold theta
  rw [neg_add_eq_iff_eq_add.mp he]
  abel

/-- B.14 in the full B01 quotient. The same identity applies to any
ordered auxiliary rows in K, before choosing either of the two holes. -/
theorem coherent_mod (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (hm' : 1 ≤ m)
    (T : Fin q → Row) (ht : ∀ i,InK (p*q) m (T i)) :
    coherent p m (head (e m) T) - theta p m T ∈ ordinary p m q := by
  rw [coherent_exact,add_sub_cancel_left]
  exact Submodule.add_mem _ (corrections_mem hp hm hm' T ht)
    (Submodule.smul_mem _ _ (both_low hp hm T ht))

theorem ordinary_sub_U (hp : 1 ≤ p) (hm : m+4 ≤ q+1) : ordinary p m q ≤ U q p :=
  ordinary_le hp hm _ fun R _=>localDet_mem p R

theorem theta_in_U (p m : ℕ) (T : Fin q → Row) : theta p m T ∈ U q p :=
  Submodule.add_mem _ (localDet_mem _ _) (Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun _ _=>localDet_mem _ _))

theorem coherent_in_U (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (hm' : 1 ≤ m)
    (T : Fin q → Row) (ht : ∀ i,InK (p*q) m (T i)) :
    coherent p m (head (e m) T) ∈ U q p := by
  have h := ordinary_sub_U hp hm (coherent_mod hp hm hm' T ht)
  exact (Submodule.sub_mem_iff_left _ (theta_in_U p m T)).mp h

end FQHEResearch.Exciton

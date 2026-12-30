import FQHEResearch.ChargedC01Invisible

/-! In a single summand of the antisymmetrizer the marked row can
be moved to the innermost position before the other rows act. -/

open MvPolynomial
namespace FQHEResearch.ChargedC01
open JainA02RelativeIdeal JainA05RowSweep JainA05RowPermutation
open JainA05LocalRows JainA02OperatorDeterminant
noncomputable section

variable {q r : ℕ} {i : Fin r} {t : Args r} {m : Marks q r}

theorem input_family (p : ℕ) (t : Args r) (m : Marks q r) : Family (input p t m) := by
  apply Family.mul _ (fam_const _)
  apply Family.mul (gauge_reg p t _).fam_C
  apply fam_prod _ (fun a u => ∏ j, factor p t u a (m a) j)
  intro a _
  apply fam_prod _ (fun j u => factor p t u a (m a) j)
  intro j _
  by_cases h : m a = some j
  · simp only [factor,if_pos h]
    exact fam_const _
  have he (u : Args r) : factor p t u a (m a) j = X a + C (0 - (t j - p * u j)) := by
    rw [factor,if_neg h,shift,zero_sub,map_neg,sub_eq_add_neg]
  simp only [he]
  exact (fam_const _).add ((reg_const 0).sub
    ((reg_const (t j)).sub ((reg_const (p:ℂ)).mul (reg_arg j)))).fam_C

theorem plain_value (d : Row) (u : Args r) (f : P q) (x : Fin (q+1) → ℂ) :
    eval x (localRow (plain d (some i) u) 0 f) =
      eval x f + u i * eval x (chargedPartial 0 f) := by
  change eval x (rowOperator 0 ((1,0) + u i • ((0,1) : Row)) f) = _
  rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  change eval x (chargedRowAt 0 1 0 f + u i • chargedRowAt 0 0 1 f) = _
  simp [chargedRowAt,chargedLiftRow,Algebra.smul_def,algebraMap_eq]

theorem plain_invisible (p : ℕ) (d : Row) (hm : m 0 = some i)
    (hu : ∀ b : Fin q, m b.succ ≠ some i) :
    invisible i (t i) (fun u => localRow (plain d (m 0) u) 0 (input p t m u)) := by
  apply invisible_of_values ((plain_family d (m 0)).bilinear (input_family p t m) (rowOperator 0))
  intro x hx w hw
  change jet _ (fun u => w u * eval x (localRow (plain d (m 0) u) 0 (input p t m u))) = 0
  simp only [hm,plain_value]
  exact Flat.zero (input_mark p hm hu hx) hw

def core (p : ℕ) (t : Args r) (m : Marks q r) (d : Fin (q+1) → Row) (u : Args r) :=
  sweepRows (input p t m u) (fun a => plain (d a) (m a) u)

theorem core_family (p : ℕ) (t : Args r) (m : Marks q r) (d : Fin (q+1) → Row) :
    Family (core p t m d) :=
  fam_sweep (R:=fun u a => plain (d a) (m a) u)
    (fun _ => plain_family _ _) _ (input_family p t m)

theorem core_invisible (p : ℕ) (hm : m 0 = some i)
    (hu : ∀ b : Fin q, m b.succ ≠ some i) (d : Fin (q+1) → Row) :
    invisible i (t i) (core p t m d) := by
  let l := List.finRange (q+1)
  let R := fun u a => plain (d a) (m a) u
  let f := fun u => localRow (R u 0) 0 (input p t m u)
  have hs (s : List (Fin (q+1))) (hn : 0 ∉ s) :
      invisible i (t i) (fun u => sweep (fun a => localRow (R u a) a) s (f u)) := by
    induction s with
    | nil => exact plain_invisible p (d 0) hm hu
    | cons a s ih =>
      rw [List.mem_cons,not_or] at hn
      have ha : m a ≠ some i := by
        cases a using Fin.cases with
        | zero => exact False.elim (hn.1 rfl)
        | succ b => exact hu b
      exact (ih hn.2).plain_row a (Ne.symm hn.1) _ _ ha
  have he (u) : core p t m d u =
      sweep (fun a => localRow (R u a) a) (l.erase 0) (f u) := by
    have hp : l.Perm (l.erase 0 ++ [0]) :=
      (List.perm_cons_erase (by simp [l] : 0 ∈ l)).trans (List.perm_append_singleton _ _).symm
    refine (sweep_perm (R u) hp (input p t m u)).trans ?_
    generalize l.erase 0 = s
    induction s with
    | nil => rfl
    | cons a s ih => simp only [List.cons_append,sweep,ih]
  rw [funext he]
  exact hs _ (List.nodup_finRange _).not_mem_erase

end
end FQHEResearch.ChargedC01

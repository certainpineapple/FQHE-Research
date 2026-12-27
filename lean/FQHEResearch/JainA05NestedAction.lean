import FQHEResearch.JainA05LocalAction

/-! Paper I, §12. The local extension can be applied before or after
taking any coefficient in variables outside a larger region. -/

open MvPolynomial Equiv
namespace FQHEResearch.JainA05NestedAction
open JainA02RelativeIdeal JainA05RankStability.Exterior JainA05LocalAction
open JainA05Detector

variable {N u a b q : ℕ}

def combine (e : Split N u a) (f : Split a b q) : Split N (u+1+b) q :=
  e.trans ((Equiv.sumCongr (Equiv.refl _) f).trans
    ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))))

theorem combine_in (e : Split N u a) (f : Split a b q) :
    inIdx (combine e f) = inIdx e ∘ inIdx f := rfl

def left (u b : ℕ) (i : Fin (u+1)) : Fin (u+1+b+1) :=
  @finSumFinEquiv (u+1) (b+1) (.inl i)

def right (u b : ℕ) (i : Fin (b+1)) : Fin (u+1+b+1) :=
  @finSumFinEquiv (u+1) (b+1) (.inr i)

theorem combine_left (e : Split N u a) (f : Split a b q) :
    outIdx (combine e f) ∘ left u b = outIdx e := by
  funext i
  change e.symm ((Equiv.sumCongr (Equiv.refl _) f).symm
    ((Equiv.sumAssoc _ _ _)
      (.inl ((@finSumFinEquiv (u+1) (b+1)).symm (left u b i))))) = _
  unfold left
  rw [Equiv.symm_apply_apply]
  rfl

theorem combine_right (e : Split N u a) (f : Split a b q) :
    outIdx (combine e f) ∘ right u b = inIdx e ∘ outIdx f := by
  funext i
  change e.symm ((Equiv.sumCongr (Equiv.refl _) f).symm
    ((Equiv.sumAssoc _ _ _)
      (.inl ((@finSumFinEquiv (u+1) (b+1)).symm (right u b i))))) = _
  unfold right
  rw [Equiv.symm_apply_apply]
  rfl

theorem regroup (e : Split N u a) (f : Split a b q) (g : P u) (j : P b) (v : P q) :
    rename (outIdx (combine e f)) (rename (left u b) g * rename (right u b) j) *
        rename (inIdx (combine e f)) v =
      rename (outIdx e) g * rename (inIdx e) (rename (outIdx f) j * rename (inIdx f) v) := by
  simp only [map_mul,rename_rename,combine_left,combine_right,combine_in,mul_assoc]

theorem coefficient_extend (e : Split N u a) (f : Split a b q) (h : Action q)
    (d : Exp u) (F : P N) :
    coefficient e d (extend (combine e f) h F) = extend f h (coefficient e d F) := by
  induction F using pure_induction e with
  | hadd F G hF hG => simp only [map_add,hF,hG]
  | hmul g z =>
    induction z using pure_induction f with
    | hadd F G hF hG => simp only [map_add,mul_add,hF,hG]
    | hmul j v =>
      rw [coefficient_pure,map_smul,(extend_acts f h).pure,← regroup,
        (extend_acts (combine e f) h).pure,regroup,coefficient_pure]

end FQHEResearch.JainA05NestedAction

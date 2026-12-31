import FQHEResearch.ChargedF05Column

/-! Powers of degree ≥ ℓ act as zero on every kept orbital. A power
sum in all the variables therefore becomes a sum over the exterior
index only, even for a vacuum column. -/

open MvPolynomial Function
noncomputable section
namespace FQHEResearch.OrbitalWindow
open JainA05RankStability.Exterior JainA02RelativeIdeal
open JainA05LocalRows JainA05Closure

variable {n q m p ℓ S t : ℕ}

def raised (S : ℕ) (f : P n) : P n := (∑ i, X i ^ S) * f

theorem raised_mem (hp : 1 ≤ p) {f : P n} (hf : f ∈ U n p) (S : ℕ) :
    raised S f ∈ U n p := by
  apply U_symmetric_mul hp hf
  intro σ
  simp only [map_sum,map_pow,rename_X]
  exact Equiv.sum_comp σ (fun i => (X i : P n)^S)

theorem raised_grade {f : P n} (hf : IsHomogeneous f t) (S : ℕ) :
    IsHomogeneous (raised S f) (S+t) := by
  apply IsHomogeneous.mul _ hf
  apply IsHomogeneous.sum
  exact fun i _ => isHomogeneous_X_pow _ _

variable (e : Layout (n+1) m q) (d : Fin q → ℕ)

private theorem join_sub (x : Fin m → Fin ℓ) (j : Fin q) :
    join e d x - Finsupp.single (e.symm (.inl j)) S = join e (update d j (d j-S)) x := by
  ext i
  obtain ⟨i,rfl⟩ := e.symm.surjective i
  cases i with
  | inl i =>
    by_cases h : i = j
    · subst i; simp
    · simp [Finsupp.single_apply,h,Ne.symm h,update_of_ne h]
  | inr i => simp

theorem column_out (j : Fin q) (f : P n) :
    column ℓ e d (X (e.symm (.inl j)) ^ S * f) =
      if S ≤ d j then column ℓ e (update d j (d j-S)) f else 0 := by
  funext x
  simp only [column_apply,X_pow_eq_monomial,coeff_monomial_mul',Finsupp.single_le_iff,
    join_out,join_sub,one_mul,ite_apply,Pi.zero_apply]

theorem column_in (j : Fin m) (f : P n) (hs : ℓ ≤ S) :
    column ℓ e d (X (e.symm (.inr j)) ^ S * f) = 0 := by
  funext x
  simp only [column_apply,X_pow_eq_monomial,coeff_monomial_mul',Finsupp.single_le_iff,
    join_in,if_neg (not_le_of_gt ((x j).isLt.trans_le hs)),Pi.zero_apply]

theorem column_raised (f : P n) (hs : ℓ ≤ S) :
    column ℓ e d (raised S f) =
      ∑ j, if S ≤ d j then column ℓ e (update d j (d j-S)) f else 0 := by
  rw [raised,Finset.sum_mul,map_sum,
    ← Equiv.sum_comp e.symm (fun i => column ℓ e d (X i ^ S * f)),Fintype.sum_sum_type]
  simp only [column_out,column_in e d _ _ hs,Finset.sum_const_zero,add_zero]

end FQHEResearch.OrbitalWindow

import FQHEResearch.ChargedF05Fock
import FQHEResearch.JainA05DetectorSplit
import FQHEResearch.JainA05RankStabilityGrade
import FQHEResearch.JainA05RankStabilityShuffle

/-! W.2. A labelled column of the orbital cut is a coefficient at
fixed outside exponents, read at every tuple of inside orbitals.
The definitions allow no inside particles. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow
open JainA05RankStability.Exterior JainA02RelativeIdeal JainA05Detector

variable {n q m ℓ : ℕ}

def labels (x : Fin m → Fin ℓ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (x i).val)

def window (ℓ : ℕ) : P n →ₗ[ℂ] State ℓ (n+1) where
  toFun f x := coeff (labels x) f
  map_add' f g := by funext x; exact coeff_add _ _ _
  map_smul' c f := by funext x; exact coeff_smul _ _ _

def join (e : Layout (n+1) m q) (d : Fin q → ℕ) (x : Fin m → Fin ℓ) : Exp n :=
  Finsupp.equivFunOnFinite.symm (Sum.elim d (fun i => (x i).val) ∘ e)

def column (ℓ : ℕ) (e : Layout (n+1) m q) (d : Fin q → ℕ) :
    P n →ₗ[ℂ] State ℓ m where
  toFun f x := coeff (join e d x) f
  map_add' f g := by funext x; exact coeff_add _ _ _
  map_smul' c f := by funext x; exact coeff_smul _ _ _

variable (e : Layout (n+1) m q) (d : Fin q → ℕ) (x : Fin m → Fin ℓ)

@[simp] theorem join_out (i : Fin q) :
    join e d x (e.symm (.inl i)) = d i := by
  change Sum.elim d (fun a => (x a).val) (e (e.symm _)) = _
  rw [Equiv.apply_symm_apply]; rfl

@[simp] theorem join_in (i : Fin m) :
    join e d x (e.symm (.inr i)) = (x i).val := by
  change Sum.elim d (fun a => (x a).val) (e (e.symm _)) = _
  rw [Equiv.apply_symm_apply]; rfl

theorem column_apply (f : P n) : column ℓ e d f x = coeff (join e d x) f := rfl

theorem column_eq (e : Split n q m) (d : Exp q) (f : P n) :
    column ℓ e d f = window ℓ (coefficient e d f) := by
  funext x
  have hi : restrictExp (inIdx e) (join e d x) = labels x :=
    Finsupp.ext fun i => join_in e d x i
  have ho : restrictExp (outIdx e) (join e d x) = d :=
    Finsupp.ext fun i => join_out e d x i
  rw [column_apply,coeff_separate e,hi,ho]
  rfl

theorem column_ne {f : P n} (h : column ℓ e d f ≠ 0) :
    ∃ x : Fin m → Fin ℓ, coeff (join e d x) f ≠ 0 := by
  by_contra! hn
  exact h (funext hn)

theorem column_bound {t : ℕ} {f : P n} (hf : IsHomogeneous f t)
    (h : column ℓ e d f ≠ 0) (i : Fin q) : d i ≤ t := by
  obtain ⟨x,hx⟩ := column_ne e d h
  have he : (join e d x).degree = t :=
    (congrFun Finsupp.degree_eq_weight_one _).trans (hf hx)
  rw [← he,degree_eq_sum,← join_out e d x i]
  exact Finset.single_le_sum (f:=fun j => join e d x j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ _)

end FQHEResearch.OrbitalWindow

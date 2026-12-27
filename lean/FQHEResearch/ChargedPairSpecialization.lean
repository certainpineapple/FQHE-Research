import FQHEResearch.ChargedDeltaHeadFactor
import FQHEResearch.ChargedLiftRow

namespace FQHEResearch
open MvPolynomial
open scoped BigOperators

noncomputable def chargedPairVarMap (q : ℕ) (w : ℂ) :
    Fin (q+2)→MvPolynomial (Fin q) ℂ :=
  Fin.cons (C w) (Fin.cons (C w) X)

noncomputable def chargedPairSpecialize (q : ℕ) (w : ℂ) :
    MvPolynomial (Fin (q+2)) ℂ →+* MvPolynomial (Fin q) ℂ :=
  eval₂Hom C (chargedPairVarMap q w)

theorem chargedPairSpecialize_C (q : ℕ) (w c : ℂ) :
    chargedPairSpecialize q w (C c)=C c := by
  simp [chargedPairSpecialize]

theorem chargedPairSpecialize_X_zero (q : ℕ) (w : ℂ) :
    chargedPairSpecialize q w (X 0)=C w := by
  simp [chargedPairSpecialize,chargedPairVarMap]

theorem chargedPairSpecialize_X_one (q : ℕ) (w : ℂ) :
    chargedPairSpecialize q w (X (1 : Fin (q+2)))=C w := by
  change chargedPairSpecialize q w (X (Fin.succ (0 : Fin (q+1))))=_
  simp [chargedPairSpecialize,chargedPairVarMap]

theorem chargedPairSpecialize_X_tail (q : ℕ) (w : ℂ) (i : Fin q) :
    chargedPairSpecialize q w (X i.succ.succ)=X i := by
  simp [chargedPairSpecialize,chargedPairVarMap]

theorem chargedPairSpecialize_rename_tail (q : ℕ) (w : ℂ)
    (p : MvPolynomial (Fin q) ℂ) :
    chargedPairSpecialize q w (rename (fun i : Fin q=>i.succ.succ) p)=p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [chargedPairSpecialize]
  | add p r hp hr => simp [map_add,hp,hr]
  | mul_X p i hp =>
    simp only [map_mul,rename_X,hp,chargedPairSpecialize_X_tail]

theorem chargedPairSpecialize_cross (q : ℕ) (w : ℂ) :
    chargedPairSpecialize q w (chargedPairCross q) =
      ∏ i : Fin q, ((X i : MvPolynomial (Fin q) ℂ)-C w)^2 := by
  classical
  simp only [chargedPairCross,map_prod,map_mul,chargedDifference,map_sub,
    chargedPairSpecialize_X_zero,chargedPairSpecialize_X_one,chargedPairSpecialize_X_tail,pow_two]

theorem chargedPairSpecialize_spectator (q : ℕ) (w : ℂ) :
    chargedPairSpecialize q w (chargedPairSpectatorFactor q) =
      (∏ i : Fin q, ((X i : MvPolynomial (Fin q) ℂ)-C w)^4)*
        (chargedVandermonde : MvPolynomial (Fin q) ℂ)^2 := by
  rw [chargedPairSpectatorFactor,map_mul,map_pow,map_pow,
    chargedPairSpecialize_cross,chargedPairSpecialize_rename_tail]
  congr 1
  rw [←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i hi
  ring

theorem chargedPairSpecialize_collapse (q : ℕ) (w : ℂ)
    (p : MvPolynomial (Fin (q+2)) ℂ) :
    chargedPairSpecialize q w (rename (chargedCollapse 0 1) p)=
      chargedPairSpecialize q w p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p r hp hr => simp [map_add,hp,hr]
  | mul_X p k hp =>
    simp only [map_mul,rename_X,hp]
    by_cases h : k=1
    · subst k
      simp [chargedCollapse,chargedPairSpecialize_X_zero,chargedPairSpecialize_X_one]
    · simp [chargedCollapse,h]

end FQHEResearch

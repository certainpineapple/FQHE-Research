import FQHEResearch.ChargedPairSpecialization
import FQHEResearch.ChargedOutsideExtraction

namespace FQHEResearch
open MvPolynomial

theorem chargedPairSpecialize_partial_tail {q : ℕ} (w : ℂ) (i : Fin (q+1))
    (p : MvPolynomial (Fin (q+3)) ℂ) :
    chargedPairSpecialize (q+1) w (chargedPartial i.succ.succ p)=
      chargedPartial i (chargedPairSpecialize (q+1) w p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [chargedPartial_C,chargedPairSpecialize_C]
  | add p r hp hr => simp [chargedPartial_add,map_add,hp,hr]
  | mul_X p k hp =>
    simp only [chargedPartial_mul,map_add,map_mul,chargedPartial_X,hp]
    refine Fin.cases ?_ ?_ k
    · have hne0 : (0 : Fin (q+3))≠i.succ.succ := Ne.symm (Fin.succ_ne_zero _)
      simp [chargedPairSpecialize_X_zero,chargedPartial_C,hne0]
    · intro k'
      refine Fin.cases ?_ ?_ k'
      · change _ = chargedPartial i (chargedPairSpecialize (q+1) w p)*
          chargedPairSpecialize (q+1) w (X (1 : Fin (q+3)))+
          chargedPairSpecialize (q+1) w p*
            chargedPartial i (chargedPairSpecialize (q+1) w (X (1 : Fin (q+3))))
        have hne1 : (1 : Fin (q+3))≠i.succ.succ := by
          change Fin.succ (0 : Fin (q+2))≠i.succ.succ
          intro h
          exact (Fin.succ_ne_zero i) (Fin.succ_inj.mp h).symm
        simp [chargedPairSpecialize_X_one,chargedPartial_C,hne1]
      · intro j
        by_cases h : j=i
        · subst j
          simp [chargedPairSpecialize_X_tail,chargedPartial_X]
        · have hh : j.succ.succ≠i.succ.succ := by simpa using h
          simp [chargedPairSpecialize_X_tail,chargedPartial_X,h,hh]

theorem chargedPairSpecialize_lift_tail {q : ℕ} (w : ℂ) (i : Fin (q+1))
    (p : Polynomial ℂ) :
    chargedPairSpecialize (q+1) w (chargedLiftRow i.succ.succ p)=chargedLiftRow i p := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [chargedLiftRow] at hp hr
    simp [chargedLiftRow,Polynomial.eval₂_add,map_add,hp,hr]
  | monomial n c =>
    simp [chargedLiftRow,Polynomial.eval₂_monomial,map_mul,map_pow,
      chargedPairSpecialize_C,chargedPairSpecialize_X_tail]

theorem chargedPairSpecialize_row_tail {q : ℕ} (w : ℂ) (i : Fin (q+1))
    (A B : Polynomial ℂ) (p : MvPolynomial (Fin (q+3)) ℂ) :
    chargedPairSpecialize (q+1) w (chargedRowAt i.succ.succ A B p)=
      chargedRowAt i A B (chargedPairSpecialize (q+1) w p) := by
  simp only [chargedRowAt,map_add,map_mul,chargedPairSpecialize_lift_tail,
    chargedPairSpecialize_partial_tail]

end FQHEResearch

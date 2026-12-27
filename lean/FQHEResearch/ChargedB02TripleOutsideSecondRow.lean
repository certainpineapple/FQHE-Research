import FQHEResearch.ChargedB02TripleSecondRowJet
import FQHEResearch.ChargedPairSpecializationRows
import FQHEResearch.ChargedResidueHeadMaps

namespace FQHEResearch
open Polynomial
open MvPolynomial

/-- An actual second-order row at a different electron commutes
with the extraction derivatives, just as the verified first-order row. -/
theorem chargedPartial_secondRowAt_other {q : ℕ} (j k : Fin (q+1)) (hne : k≠j)
    (A B C : ℂ[X]) (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPartial j (chargedSecondRowAt k A B C p)=
      chargedSecondRowAt k A B C (chargedPartial j p) := by
  simp only [chargedSecondRowAt,chargedPartial_add,chargedPartial_rowAt_other j k hne,
    chargedPartial_mul,chargedPartial_lift_other j k hne,zero_mul,zero_add,
    chargedPartial_commute j k]

theorem chargedSecondRowAt_Cmul {q : ℕ} (i : Fin (q+1)) (A B C : ℂ[X])
    (z : ℂ) (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedSecondRowAt i A B C (MvPolynomial.C z*p)=
      MvPolynomial.C z*chargedSecondRowAt i A B C p := by
  simp only [chargedSecondRowAt,chargedRowAt,chargedPartial_mul,chargedPartial_C,
    zero_mul,zero_add]
  ring

theorem chargedHeadSpecialize_partial_tail {q : ℕ} (w : ℂ) (i : Fin (q+1))
    (p : MvPolynomial (Fin (q+2)) ℂ) :
    chargedResidueHeadSpecialize (q+1) w (chargedPartial i.succ p)=
      chargedPartial i (chargedResidueHeadSpecialize (q+1) w p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [chargedPartial_C,chargedResidueHeadSpecialize_C]
  | add p r hp hr => simp [chargedPartial_add,map_add,hp,hr]
  | mul_X p k hp =>
    simp only [chargedPartial_mul,map_add,map_mul,chargedPartial_X,hp]
    refine Fin.cases ?_ ?_ k
    · have hne0 : (0 : Fin (q+2))≠i.succ := Ne.symm (Fin.succ_ne_zero i)
      simp [chargedResidueHeadSpecialize_X_zero,chargedPartial_C,hne0]
    · intro j
      by_cases h : j=i
      · subst j
        simp [chargedResidueHeadSpecialize_X_succ,chargedPartial_X]
      · have hh : j.succ≠i.succ := by simpa using h
        simp [chargedResidueHeadSpecialize_X_succ,chargedPartial_X,h,hh]

theorem chargedHeadSpecialize_lift_tail {q : ℕ} (w : ℂ) (i : Fin (q+1))
    (p : ℂ[X]) :
    chargedResidueHeadSpecialize (q+1) w (chargedLiftRow i.succ p)=chargedLiftRow i p := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [chargedLiftRow] at hp hr
    simp [chargedLiftRow,Polynomial.eval₂_add,map_add,hp,hr]
  | monomial n c =>
    simp [chargedLiftRow,Polynomial.eval₂_monomial,map_mul,map_pow,
      chargedResidueHeadSpecialize_C,chargedResidueHeadSpecialize_X_succ]

theorem chargedTripleSpecialize_partial_tail {q : ℕ} (w : ℂ) (i : Fin (q+1))
    (p : MvPolynomial (Fin (q+4)) ℂ) :
    chargedTripleSpecialize (q+1) w (chargedPartial i.succ.succ.succ p)=
      chargedPartial i (chargedTripleSpecialize (q+1) w p) := by
  simp only [chargedTripleSpecialize,RingHom.comp_apply,chargedPairSpecialize_partial_tail,
    chargedHeadSpecialize_partial_tail]

theorem chargedTripleSpecialize_lift_tail {q : ℕ} (w : ℂ) (i : Fin (q+1))
    (p : ℂ[X]) :
    chargedTripleSpecialize (q+1) w (chargedLiftRow i.succ.succ.succ p)=chargedLiftRow i p := by
  simp only [chargedTripleSpecialize,RingHom.comp_apply,chargedPairSpecialize_lift_tail,
    chargedHeadSpecialize_lift_tail]

theorem chargedTripleSpecialize_secondRowAt_tail {q : ℕ} (w : ℂ) (i : Fin (q+1))
    (A B C : ℂ[X]) (p : MvPolynomial (Fin (q+4)) ℂ) :
    chargedTripleSpecialize (q+1) w (chargedSecondRowAt i.succ.succ.succ A B C p)=
      chargedSecondRowAt i A B C (chargedTripleSpecialize (q+1) w p) := by
  simp only [chargedSecondRowAt,chargedRowAt,map_add,map_mul,
    chargedTripleSpecialize_lift_tail,chargedTripleSpecialize_partial_tail]

/-- Exact extraction commute for an arbitrary remaining second-order
spectator row. This is needed to reorder disjoint physical groups
without pretending that outside row derivatives are absent. -/
theorem chargedTripleExtract_secondRowAt_tail {q : ℕ} (w : ℂ) (i : Fin (q+1))
    (A B C : ℂ[X]) (p : MvPolynomial (Fin (q+4)) ℂ) :
    chargedTripleExtract (q+1) w (chargedSecondRowAt i.succ.succ.succ A B C p)=
      chargedSecondRowAt i A B C (chargedTripleExtract (q+1) w p) := by
  have h1 : i.succ.succ.succ≠(1 : Fin (q+4)) := by
    intro he
    have hv := congrArg Fin.val he
    change i.val+1+1+1=1 at hv
    omega
  have h2 : i.succ.succ.succ≠(2 : Fin (q+4)) := by
    intro he
    have hv := congrArg Fin.val he
    change i.val+1+1+1=2 at hv
    omega
  simp only [chargedTripleExtract,chargedPartial_secondRowAt_other 2 _ h2,
    chargedPartial_secondRowAt_other 1 _ h1,chargedTripleSpecialize_secondRowAt_tail,
    chargedSecondRowAt_Cmul]

end FQHEResearch

import FQHEResearch.JainA05DetectorCoeff

namespace FQHEResearch.JainA05Detector
open MvPolynomial Equiv JainA02RelativeIdeal JainA05RankStability.Exterior

variable {N u q : ℕ}

noncomputable def restrictExp (f : Fin (u+1) → Fin (N+1)) (d : Exp N) : Exp u :=
  Finsupp.equivFunOnFinite.symm (fun i => d (f i))

theorem split_exp (e : Split N u q) (a : Exp u) (b : Exp q) (d : Exp N) :
    Finsupp.mapDomain (outIdx e) a + Finsupp.mapDomain (inIdx e) b = d ↔
      a = restrictExp (outIdx e) d ∧ b = restrictExp (inIdx e) d := by
  have ho (i : Fin (u+1)) :
      (Finsupp.mapDomain (outIdx e) a + Finsupp.mapDomain (inIdx e) b) (outIdx e i) = a i := by
    rw [Finsupp.add_apply,Finsupp.mapDomain_apply (outIdx_inj e),
      Finsupp.mapDomain_notin_range,add_zero]
    rintro ⟨j,h⟩
    exact idx_ne e i j h.symm
  have hi (i : Fin (q+1)) :
      (Finsupp.mapDomain (outIdx e) a + Finsupp.mapDomain (inIdx e) b) (inIdx e i) = b i := by
    rw [Finsupp.add_apply,Finsupp.mapDomain_apply (inIdx_inj e),
      Finsupp.mapDomain_notin_range,zero_add]
    rintro ⟨j,h⟩
    exact idx_ne e j i h
  constructor
  · intro h
    rw [h] at ho hi
    exact ⟨Finsupp.ext fun i => (ho i).symm,Finsupp.ext fun i => (hi i).symm⟩
  · rintro ⟨ha,hb⟩
    ext i
    obtain ⟨x,rfl⟩ := e.symm.surjective i
    cases x with
    | inl i => exact (ho i).trans (DFunLike.congr_fun ha i)
    | inr i => exact (hi i).trans (DFunLike.congr_fun hb i)

theorem coeff_separate (e : Split N u q) (d : Exp N) (F : P N) :
    coeff d F =
      coeff (restrictExp (inIdx e) d) (coefficient e (restrictExp (outIdx e) d) F) := by
  induction F using pure_induction e with
  | hadd F G hF hG => rw [map_add,coeff_add,coeff_add,hF,hG]
  | hmul f g =>
    rw [coefficient_pure,coeff_smul,smul_eq_mul]
    induction f using MvPolynomial.induction_on' with
    | add f f' h h' => rw [map_add,add_mul,coeff_add,h,h',coeff_add,add_mul]
    | monomial a x =>
      induction g using MvPolynomial.induction_on' with
      | add g g' h h' => rw [map_add,mul_add,coeff_add,h,h',coeff_add,mul_add]
      | monomial b y =>
        simp only [rename_monomial,rename_monomial,monomial_mul,coeff_monomial,coeff_monomial,
          coeff_monomial,split_exp]
        by_cases ha : a = restrictExp (outIdx e) d <;>
          by_cases hb : b = restrictExp (inIdx e) d <;> simp [ha,hb]

theorem coefficient_ext (e : Split N u q) (F G : P N)
    (h : ∀ d, coefficient e d F = coefficient e d G) : F = G := by
  ext d
  rw [coeff_separate e,coeff_separate e d G,h]

theorem shift_rename (f : Fin (q+1) → Fin (N+1)) (z : Fin (N+1) → ℂ) (F : P q) :
    shift z (rename f F) = rename f (shift (z ∘ f) F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hF hG => simp only [map_add,hF,hG]
  | mul_X F i hF => simp [hF]

theorem shift_zero (F : P q) : shift 0 F = F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hF hG => simp only [map_add,hF,hG]
  | mul_X F i hF => simp [hF]

end FQHEResearch.JainA05Detector

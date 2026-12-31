import FQHEResearch.ChargedF05Slots

/-! The determinant of the row symbols is formed before the
differential columns act, using the two-copy bridge. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA05LocalRows JainA05PairJet JainA05PairSweep JainA05PairSum

variable {n p : ℕ}

theorem one_term (p : ℕ) (w : ℂ) (r : Fin (n+3) → Row) (σ : Perm (Fin (n+3))) :
    weight p w r σ • (∏ i, chargedLiftRow i (tail (r ∘ σ) i).2) =
      ((Perm.sign σ:ℤ) : V (n+1)) * ∏ i, singleMatrix p w r (σ i) i := by
  rw [smul_eq_C_mul,weight,signC,map_mul,map_mul,map_intCast]
  conv_rhs => rhs; rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [singleMatrix,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,
    tail,Function.comp_apply]
  rw [← Fin.succ_zero_eq_one]
  ring

theorem two_term (p : ℕ) (u v : ℂ) (r : Fin (n+5) → Row) (σ : Perm (Fin (n+5))) :
    factorTwo p u v r σ • (∏ i, chargedLiftRow i (tail (tail (r ∘ σ)) i).2) =
      ((Perm.sign σ:ℤ) : V (n+1)) * ∏ i, doubleMatrix p u v r (σ i) i := by
  rw [smul_eq_C_mul,factorTwo,weight,signC]
  conv_rhs => rhs; rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [doubleMatrix,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,tail,Function.comp_apply,
    map_mul,map_intCast]
  repeat rw [← Fin.succ_zero_eq_one]
  ring

theorem jet_one (hp : 1 ≤ p) (w : ℂ) (f : Uni) (g : Fin (n+2) → Uni) :
    oneRead p w (localDet p (singleRows p f g)) =
      chargedPowerPairScalar p 1 • bridge p 1 0 (oneInput p w)
        (C (f.eval w) * (matrixOne w g).det) := by
  rw [oneRead,first_pair hp,spec_one,← singleMatrix_det p,Matrix.det_apply',map_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [← one_term]
  exact pure_sweep _ _ _ _ (one_slot w f g σ)

theorem jet_two (hp : 1 ≤ p) (u v : ℂ) (f h : Uni) (g : Fin (n+3) → Uni) :
    twoRead p u v (localDet p (doubleRows p f h g)) =
      (chargedPowerPairScalar p 1)^2 • bridge p 1 0 (twoInput p u v)
        (C (f.eval v*h.eval u - f.eval u*h.eval v) * (matrixTwo u v g).det) := by
  rw [jet_rows u v hp,← doubleMatrix_det p,Matrix.det_apply',map_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [← two_term]
  exact pure_sweep _ _ _ _ (two_slots u v f h g σ)

end FQHEResearch.OrbitalWindow.Mark

import FQHEResearch.JainA05DetectorSweep
import FQHEResearch.JainA05DetectorOccupy

namespace FQHEResearch.JainA05Detector
open MvPolynomial Equiv JainA02RelativeIdeal JainA05RankStability.Exterior JainA05LocalRows JainA05RowSweep JainA05RowProducts JainA02OperatorDeterminant

variable {q p : ℕ}

noncomputable def sign (σ : Perm (Fin (q+1))) : ℂ := ((Perm.sign σ : ℤ) : ℂ)

noncomputable def det (H : P q) (R : Fin (q+1) → Row) : P q :=
  ∑ σ : Perm (Fin (q+1)), sign σ • sweepRows H (R ∘ σ)

theorem det_apply (p : ℕ) (R : Fin (q+1) → Row) :
    det (chargedVandermonde ^ p) R = localDet p R := rfl

theorem order_le (hp : 1 ≤ p) (j : Fin 3) : order p j ≤ p := by
  unfold order ell
  split_ifs <;> omega

theorem skip_high (hp : 1 ≤ p) (τ : Perm (Fin 3)) (w : ℂ)
    (z : Fin (q+1) → ℂ) (d : Exp q) (u v : Row) (t : Fin (q+1) → Row)
    (ht : ∀ i, High p w (t i)) (H : P (q+2))
    (σ : Perm (Fin (q+3))) (i : Fin (q+3)) (hi : i = 0 ∨ i = 1)
    (h0 : σ i ≠ 0) (h1 : σ i ≠ 1) :
    atPair (leftOrder p τ) (rightOrder p τ) w z d
      (sweepRows H (prepend u v t ∘ σ)) = 0 := by
  have hh : High p w ((prepend u v t ∘ σ) i) := by
    obtain ⟨a,ha⟩ := Fin.exists_succ_eq_of_ne_zero h0
    obtain ⟨b,hb⟩ := Fin.exists_succ_eq_of_ne_zero (show a ≠ 0 from
      fun h => h1 (by rw [← ha,h];rfl))
    rw [Function.comp_apply,← ha,← hb,prepend_succ]
    exact ht _
  change coeff ((d.cons (rightOrder p τ)).cons (leftOrder p τ))
    (shift (prepend w w z) _) = 0
  apply high_sweep hh
  · rcases hi with rfl | rfl <;> rfl
  · rcases hi with rfl | rfl
    · exact order_le hp _
    · exact order_le hp _

theorem head_det (hp : 1 ≤ p) (τ : Perm (Fin 3)) (w : ℂ)
    (z : Fin (q+1) → ℂ) (d : Exp q) (r : Polynomial ℂ)
    (t : Fin (q+1) → Row) (ht : ∀ i, High p w (t i)) (H : P (q+2)) :
    let R := dedicated p w r
    atPair (leftOrder p τ) (rightOrder p τ) w z d
      (det ((chargedDifference 0 1)^p * H) (prepend (E R) (prime p R) t)) =
      (edge p τ * 2 * (r.eval w)^2) *
        coeff d (shift z (det (chargedPairSpecialize (q+1) w H) t)) := by
  dsimp only
  rw [det,map_sum,peel]
  · rw [det,map_sum,coeff_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    have hs : sign (occupy 0 σ) = sign σ := by simp [sign,occupy]
    have ht' : sign (occupy 1 σ) = -sign σ := by simp [sign,occupy]
    rw [hs,ht',neg_smul,occupy_zero,occupy_one,map_neg,← sub_eq_add_neg,
      ← map_sub,← smul_sub,map_smul,read_sweep hp,map_smul,coeff_smul,
      smul_eq_mul,smul_eq_mul,mul_left_comm]
  · intro σ i hi h0 h1
    rw [map_smul,skip_high hp τ w z d _ _ t ht _ σ i hi h0 h1,smul_zero]

end FQHEResearch.JainA05Detector

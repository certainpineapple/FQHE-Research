import FQHEResearch.ChargedB02QPLowerPairCore

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- Exchange of distinct actual second-order rows extends to any
permutation of the electron-coordinate list. -/
theorem chargedQPSecondRowsApply_perm {I : Type*} {q : ℕ}
    (A B C : I→ℂ[X]) (r : Fin (q+1)→I) {l m : List (Fin (q+1))}
    (h : l.Perm m) (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedQPSecondRowsApply A B C r l H=chargedQPSecondRowsApply A B C r m H := by
  induction h with
  | nil => rfl
  | cons i h ih => simp only [chargedQPSecondRowsApply,ih]
  | swap i j l =>
    simp only [chargedQPSecondRowsApply]
    by_cases hij : i=j
    · subst j; rfl
    · exact chargedSecondRowAt_commute j i (Ne.symm hij) _ _ _ _ _ _ _
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem chargedQPProjectOnList_perm {I : Type*} [Fintype I] {q : ℕ}
    (A B C : I→ℂ[X]) (T : (Fin (q+1)→I)→ℂ)
    {l m : List (Fin (q+1))} (h : l.Perm m)
    (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedQPProjectOnList A B C T l H=chargedQPProjectOnList A B C T m H := by
  classical
  unfold chargedQPProjectOnList
  apply Finset.sum_congr rfl
  intro r hr
  rw [chargedQPSecondRowsApply_perm A B C r h H]

/-- Exact physical weighted pair recurrence for arbitrary lower-row
polynomials. The pair is removed before the remaining actual rows. -/
theorem chargedQPLowerPair_weighted_recurrence_of_list {I : Type*} [Fintype I] {q : ℕ}
    (A B : I→ℂ[X]) (T : (Fin (q+3)→I)→ℂ) (hAlt : chargedTensorAlt T)
    (l : List (Fin (q+1))) (w : ℂ) (W : ℂ[X]) :
    chargedPairReduction (q+1) w
      (chargedQPProjectOnList A B (fun _=>0) T
        (l.map (fun i : Fin (q+1)=>i.succ.succ)++[0,1])
        (chargedQPWeight (q+3) W*chargedVandermonde^2))=
      MvPolynomial.C (4*(W.eval w)^2)*
        chargedQPProjectOnList A B (fun _=>0) (chargedQPPairContraction T A B w) l
          (chargedQPWeight (q+1) (W*(X-C w)^4)*chargedVandermonde^2) := by
  classical
  let H := chargedQPWeight (q+3) W*chargedPairSpectatorFactor (q+1)
  have he : chargedQPWeight (q+3) W*(chargedVandermonde : MvPolynomial (Fin (q+3)) ℂ)^2 =
      (chargedDifference (0 : Fin (q+3)) 1)^2*H := by
    rw [chargedVandermonde_sq_two_heads]
    dsimp only [H]
    ring
  rw [he]
  unfold chargedQPProjectOnList
  simp only [map_sum,chargedPairReduction_C_mul,chargedQPSecondRowsApply_append,
    chargedQPSecondRowsApply_pair_tail,chargedQPSecondRowsApply,chargedSecondRowAt_zero_C]
  rw [chargedPairSuffix_sum]
  have hsum :
      (∑ u : Fin (q+1)→I,∑ j : I,∑ i : I,
        (MvPolynomial.C (T (Fin.cons i (Fin.cons j u)))*chargedQPSecondRowsApply A B (fun _=>0) u l
          (chargedPairReduction (q+1) w
            (chargedRowAt 0 (A i) (B i) (chargedRowAt 1 (A j) (B j) ((chargedDifference 0 1)^2*H)))))) =
      ∑ u : Fin (q+1)→I,chargedQPSecondRowsApply A B (fun _=>0) u l
        (∑ j : I,∑ i : I,MvPolynomial.C (T (Fin.cons i (Fin.cons j u)))*
          chargedPairReduction (q+1) w
            (chargedRowAt 0 (A i) (B i) (chargedRowAt 1 (A j) (B j) ((chargedDifference 0 1)^2*H)))) := by
    simp only [chargedQPSecondRowsApply_sum,chargedQPSecondRowsApply_Cmul]
  have hmain :
      (∑ u : Fin (q+1)→I,∑ j : I,∑ i : I,
        (MvPolynomial.C (T (Fin.cons i (Fin.cons j u)))*chargedQPSecondRowsApply A B (fun _=>0) u l
          (chargedPairReduction (q+1) w
            (chargedRowAt 0 (A i) (B i) (chargedRowAt 1 (A j) (B j) ((chargedDifference 0 1)^2*H)))))) =
        MvPolynomial.C (4*(W.eval w)^2)*
          ∑ u : Fin (q+1)→I,MvPolynomial.C (chargedQPPairContraction T A B w u)*
            chargedQPSecondRowsApply A B (fun _=>0) u l
              (chargedQPWeight (q+1) (W*(X-C w)^4)*chargedVandermonde^2) := by
    rw [hsum]
    simp_rw [chargedQPLowerPair_sum_physical A B T hAlt]
    have hW : chargedPairSpecialize (q+1) w H =
        MvPolynomial.C ((W.eval w)^2)*
          (chargedQPWeight (q+1) (W*(X-C w)^4)*chargedVandermonde^2) :=
      chargedQPWeight_pairFactor (q+1) W w
    rw [hW]
    simp only [chargedQPSecondRowsApply_Cmul,map_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    simp only [mul_assoc,chargedQPSecondRowsApply_Cmul]
    ring
  simpa only [Fin.cons_zero,Fin.cons_succ] using hmain

/-- Canonical Fin-range order is equivalent to the head-pair-last
operator order by actual commuting physical rows. -/
theorem chargedQPLowerPair_weighted_recurrence {I : Type*} [Fintype I] {q : ℕ}
    (A B : I→ℂ[X]) (T : (Fin (q+3)→I)→ℂ) (hAlt : chargedTensorAlt T)
    (w : ℂ) (W : ℂ[X]) :
    chargedPairReduction (q+1) w
      (chargedQPProjectOnList A B (fun _=>0) T (List.finRange (q+3))
        (chargedQPWeight (q+3) W*chargedVandermonde^2))=
      MvPolynomial.C (4*(W.eval w)^2)*
        chargedQPProjectOnList A B (fun _=>0) (chargedQPPairContraction T A B w) (List.finRange (q+1))
          (chargedQPWeight (q+1) (W*(X-C w)^4)*chargedVandermonde^2) := by
  have he : List.finRange (q+3)=[0,1]++(List.finRange (q+1)).map (fun i=>i.succ.succ) := by
    rw [List.finRange_succ_eq_map,List.finRange_succ_eq_map,List.map_cons,List.map_map]
    rfl
  have hp : (List.finRange (q+3)).Perm ((List.finRange (q+1)).map (fun i=>i.succ.succ)++[0,1]) := by
    rw [he]
    apply List.perm_append_comm
  rw [chargedQPProjectOnList_perm A B (fun _=>0) T hp]
  exact chargedQPLowerPair_weighted_recurrence_of_list A B T hAlt (List.finRange (q+1)) w W

end FQHEResearch

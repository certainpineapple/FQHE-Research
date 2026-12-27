import FQHEResearch.ChargedB02PowerHigh

namespace FQHEResearch.PowerQP
open MvPolynomial

theorem trimerRead_Cmul (p q : ℕ) (w c : ℂ) (H : MvPolynomial (Fin (q+3)) ℂ) :
    trimerRead p q w (C c*H)=C c*trimerRead p q w H := by
  simpa only [Algebra.smul_def,RingHom.id_apply,MvPolynomial.algebraMap_eq] using
    (trimerRead p q w).map_smul c H

theorem trimerRead_tail {q : ℕ} (p : ℕ) (w : ℂ) (i : Fin (q+1))
    (A B F : Polynomial ℂ) (H : MvPolynomial (Fin (q+4)) ℂ) :
    trimerRead p (q+1) w (chargedSecondRowAt i.succ.succ.succ A B F H) =
    chargedSecondRowAt i A B F (trimerRead p (q+1) w H) := by
  match p with
  | 0 | 1 => exact chargedTripleSpecialize_secondRowAt_tail w i A B F H
  | 2 => exact chargedTripleExtract_secondRowAt_tail w i A B F H
  | k+3 =>
    rw [trimerRead,sequential,LinearMap.comp_apply,face_second_tail,LinearMap.comp_apply]
    change chargedResidueHeadSpecialize (q+1) w (chargedPowerDiff 0 _ _) = _
    rw [powerDiff_second _ _ (Fin.succ_ne_zero i)]
    simp only [chargedSecondRowAt,chargedRowAt,map_add,map_mul,chargedHeadSpecialize_lift_tail,
      chargedHeadSpecialize_partial_tail]
    rfl

private theorem diff_indep {q : ℕ} (i : Fin (q+1)) (k : ℕ)
    (P H : MvPolynomial (Fin (q+1)) ℂ) (h : chargedPartial i P = 0) :
    chargedPowerDiff i k (P*H) = P * chargedPowerDiff i k H := by
  induction k generalizing H with
  | zero => rfl
  | succ k ih => simp only [chargedPowerDiff,chargedPartial_mul,h,zero_mul,zero_add,ih]

private theorem ne1 {q : ℕ} (i : Fin q) : i.succ.succ.succ ≠ (1:Fin (q+3)) := by
  intro e
  exact Fin.succ_ne_zero _ (Fin.succ_inj.mp e)

private theorem ne2 {q : ℕ} (i : Fin q) : i.succ.succ.succ ≠ (2:Fin (q+3)) := by
  intro e
  exact Fin.succ_ne_zero _ (Fin.succ_inj.mp (Fin.succ_inj.mp e))

private theorem read_rename (p q : ℕ) (w : ℂ) (P : MvPolynomial (Fin q) ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    trimerRead p q w (rename (fun i : Fin q => i.succ.succ.succ) P * H) =
      P * trimerRead p q w H := by
  match p with
  | 0 | 1 =>
    change chargedTripleSpecialize q w _ = _
    rw [map_mul,chargedTripleSpecialize_rename_tail]
    rfl
  | 2 => exact chargedQPTripleExtract_mul_rename_tail q w P H
  | k+3 =>
    have h1 := chargedQPPartial_rename_independent (1 : Fin (q+3)) _ ne1 P
    have h0 := chargedQPPartial_rename_independent (0 : Fin (q+1)) Fin.succ Fin.succ_ne_zero P
    have e : rename (fun i : Fin q => i.succ.succ.succ) P =
        rename (fun i : Fin (q+1) => i.succ.succ) (rename Fin.succ P) := by
      rw [rename_rename]
      rfl
    change chargedResidueHeadSpecialize q w
      (chargedPowerDiff 0 (2*(k+3)) (chargedPairSpecialize (q+1) w
        (chargedPowerDiff 1 k (rename (fun i : Fin q => i.succ.succ.succ) P * H)))) = _
    rw [diff_indep _ _ _ _ h1,e,map_mul,chargedPairSpecialize_rename_tail,
      diff_indep _ _ _ _ h0,map_mul,chargedResidueHeadSpecialize_rename_tail]
    rfl

/-- A multi-high trimer need not give a simple product weight. It still
preserves the whole remaining Vandermonde, which suffices for induction. -/
theorem tail_factor (p q : ℕ) (w : ℂ) (A B F D E G J K L : Polynomial ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    ∃ R : MvPolynomial (Fin q) ℂ,
    trimerRead p q w (ordered q A B F D E G J K L (chargedVandermonde^p*H)) =
      chargedVandermonde^p*R := by
  let P := (chargedVandermonde : MvPolynomial (Fin q) ℂ)^p
  let Q := rename (fun j : Fin q=>j.succ.succ.succ) P
  let S := chargedTripleLocalDelta q^p*chargedTripleCross q^p*H
  have he : (chargedVandermonde : MvPolynomial (Fin (q+3)) ℂ)^p*H = Q*S := by
    rw [chargedVandermonde_three_heads]
    simp only [Q,P,S,map_pow,mul_pow]
    ring
  have h0 : chargedPartial (0 : Fin (q+3)) Q=0 :=
    chargedQPPartial_rename_independent 0 _ (fun i=>Fin.succ_ne_zero _) P
  have h1 : chargedPartial (1 : Fin (q+3)) Q=0 := chargedQPPartial_rename_independent 1 _ ne1 P
  have h2 : chargedPartial (2 : Fin (q+3)) Q=0 := chargedQPPartial_rename_independent 2 _ ne2 P
  rw [he,ordered,chargedSecondRowAt_mul_independent 2 _ _ _ Q S h2,
    chargedSecondRowAt_mul_independent 1 _ _ _ Q _ h1,
    chargedSecondRowAt_mul_independent 0 _ _ _ Q _ h0]
  exact ⟨_,read_rename p q w P _⟩

noncomputable def spectator (p q : ℕ) : MvPolynomial (Fin (q+3)) ℂ :=
  chargedTripleCross q^p * rename (fun j : Fin q => j.succ.succ.succ)
    ((chargedVandermonde : MvPolynomial (Fin q) ℂ)^p)

theorem delta_factor (p q : ℕ) :
    (chargedVandermonde : MvPolynomial (Fin (q+3)) ℂ)^p =
    chargedTripleLocalDelta q^p * spectator p q := by
  rw [chargedVandermonde_three_heads]
  simp only [spectator,map_pow,mul_pow,mul_assoc]

theorem trimer_factor (p q : ℕ) (W : Polynomial ℂ) (w : ℂ) :
    chargedTripleSpecialize q w (chargedQPWeight (q+3) W*spectator p q) =
      C ((W.eval w)^3)*
      (chargedQPWeight q (W*(Polynomial.X-Polynomial.C w)^(3*p))*chargedVandermonde^p) := by
  rw [map_mul,chargedQPWeight_tripleSpecialize,spectator,map_mul,map_pow,
    chargedTripleSpecialize_rename_tail,chargedQPWeight_mul,chargedQPWeight_centerPower]
  simp only [chargedTripleCross,map_pow,map_prod,map_mul,map_sub,chargedTripleSpecialize_X0,
    chargedTripleSpecialize_X1,chargedTripleSpecialize_X2,chargedTripleSpecialize_Xtail,
    ← Finset.prod_pow,pow_mul,show ∀ a : MvPolynomial (Fin q) ℂ, a^3=a*a*a from fun a=>by ring,
    mul_assoc]

end FQHEResearch.PowerQP

import FQHEResearch.ChargedB02PowerFace

namespace FQHEResearch.PowerQP
open MvPolynomial

theorem powerDiff_second {q : ℕ} (i j : Fin (q+1)) (hne : j≠i)
    (k : ℕ) (A B F : Polynomial ℂ) (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPowerDiff i k (chargedSecondRowAt j A B F H) =
    chargedSecondRowAt j A B F (chargedPowerDiff i k H) := by
  induction k generalizing H with
  | zero => rfl
  | succ k ih => simp only [chargedPowerDiff,chargedPartial_secondRowAt_other i j hne,ih]

theorem face_second_tail {q : ℕ} (k : ℕ) (w : ℂ) (i : Fin (q+1))
    (A B F : Polynomial ℂ) (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedPowerPairReduction k (q+1) w (chargedSecondRowAt i.succ.succ A B F H) =
    chargedSecondRowAt i A B F (chargedPowerPairReduction k (q+1) w H) := by
  have hne : i.succ.succ ≠ (1:Fin (q+3)) := by
    intro h
    exact Fin.succ_ne_zero i (Fin.succ_inj.mp h)
  change chargedPairSpecialize (q+1) w (chargedPowerDiff 1 (k-1) _) = _
  rw [powerDiff_second _ _ hne,chargedPairSpecialize_secondRowAt_tail]
  rfl

noncomputable def ordered (q : ℕ) (A B F D E G J K L : Polynomial ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) : MvPolynomial (Fin (q+3)) ℂ :=
  chargedSecondRowAt 0 A B F (chargedSecondRowAt 1 D E G (chargedSecondRowAt 2 J K L H))

theorem face_ordered (k q : ℕ) (w : ℂ) (A B F D E G J K L : Polynomial ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedPowerPairReduction (k+1) (q+1) w (ordered q A B F D E G J K L H) =
    chargedSecondRowAt 0 J K L (chargedPowerPairReduction (k+1) (q+1) w
      (chargedSecondRowAt 0 A B F (chargedSecondRowAt 1 D E G H))) := by
  have h12 : (1 : Fin (q+3)) ≠ 2 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  have h02 : (0 : Fin (q+3)) ≠ 2 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  rw [ordered,chargedSecondRowAt_commute 1 2 h12,chargedSecondRowAt_commute 0 2 h02]
  exact face_second_tail _ _ 0 _ _ _ _

private noncomputable def rem (q : ℕ) : MvPolynomial (Fin (q+3)) ℂ :=
  (X 2-X 0)*(X 2-X 1)

private theorem factor (p q : ℕ) (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleLocalDelta q ^ p * H = chargedDifference 0 1 ^ p * (rem q ^ p * H) := by
  simp only [chargedTripleLocalDelta,chargedDifference,rem,mul_pow,mul_assoc]

private theorem rem_spec (p q : ℕ) (w : ℂ) (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedPairSpecialize (q+1) w (rem q ^ p * H) =
    (X 0-C w)^(2*p)*chargedPairSpecialize (q+1) w H := by
  have hx : chargedPairSpecialize (q+1) w (X 2) = X 0 := chargedPairSpecialize_X_tail _ _ 0
  simp only [rem,map_mul,map_pow,map_sub,hx,chargedPairSpecialize_X_zero,
    chargedPairSpecialize_X_one,pow_mul,pow_two]

noncomputable def sequential (k q : ℕ) (w : ℂ) :
    MvPolynomial (Fin (q+3)) ℂ →ₗ[ℂ] MvPolynomial (Fin q) ℂ :=
  (headRead (2*(k+3)) q w).comp (chargedPowerPairReduction (k+1) (q+1) w)

private theorem last_row (k q : ℕ) (w : ℂ) (J K : Polynomial ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    headRead (2*(k+3)) q w (chargedSecondRowAt 0 J K 0
      (chargedPairSpecialize (q+1) w (rem q ^ (k+3) * H))) =
      C ((2*(k+3)).factorial:ℂ) *
      (C (J.eval w + ((2*(k+3):ℕ):ℂ)*K.derivative.eval w)*chargedTripleSpecialize q w H +
        C (((2*(k+3)+1:ℕ):ℂ)*K.eval w)*chargedResidueHeadSpecialize q w
          (chargedPartial 0 (chargedPairSpecialize (q+1) w H))) := by
  rw [rem_spec,chargedSecondRowAt_zero_C]
  generalize he : 2*(k+3) = m
  cases m with
  | zero => omega
  | succ m => exact headRead_row m q w J K _

theorem sequential_low_pair (k q : ℕ) (w : ℂ) (A B D E J K L : Polynomial ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    sequential k q w (ordered q A B 0 D E 0 J K L (chargedTripleLocalDelta q^(k+3)*H)) = 0 := by
  rw [sequential,LinearMap.comp_apply,face_ordered,factor,face_low_high,chargedSecondRowAt_Cmul,
    headRead_Cmul]
  simp

theorem sequential_high_middle (k q : ℕ) (w : ℂ) (A B D E G J K : Polynomial ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    sequential k q w (ordered q A B 0 D E G J K 0 (chargedTripleLocalDelta q^(k+3)*H)) =
      C (-((k+3).factorial:ℂ)*B.eval w*G.eval w)*
      (C ((2*(k+3)).factorial:ℂ) *
      (C (J.eval w + ((2*(k+3):ℕ):ℂ)*K.derivative.eval w)*chargedTripleSpecialize q w H +
        C (((2*(k+3)+1:ℕ):ℂ)*K.eval w)*chargedResidueHeadSpecialize q w
          (chargedPartial 0 (chargedPairSpecialize (q+1) w H)))) := by
  rw [sequential,LinearMap.comp_apply,face_ordered,factor,face_low_high,chargedSecondRowAt_Cmul,
    headRead_Cmul,last_row]

theorem sequential_high_first (k q : ℕ) (w : ℂ) (A B F D E J K : Polynomial ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    sequential k q w (ordered q A B F D E 0 J K 0 (chargedTripleLocalDelta q^(k+3)*H)) =
      C (((k+3).factorial:ℂ)*E.eval w*F.eval w)*
      (C ((2*(k+3)).factorial:ℂ) *
      (C (J.eval w + ((2*(k+3):ℕ):ℂ)*K.derivative.eval w)*chargedTripleSpecialize q w H +
        C (((2*(k+3)+1:ℕ):ℂ)*K.eval w)*chargedResidueHeadSpecialize q w
          (chargedPartial 0 (chargedPairSpecialize (q+1) w H)))) := by
  rw [sequential,LinearMap.comp_apply,face_ordered,factor,face_high_low,chargedSecondRowAt_Cmul,
    headRead_Cmul,last_row]

end FQHEResearch.PowerQP

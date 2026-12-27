import FQHEResearch.ChargedB02PowerHead

namespace FQHEResearch.PowerQP
open MvPolynomial

/-! The first face of the sequential trimer coefficient for p ≥ 3. -/

variable {q k : ℕ}

private def Lead (d : MvPolynomial (Fin (q+1)) ℂ) (k : ℕ)
    (H E : MvPolynomial (Fin (q+1)) ℂ) : Prop :=
  ∃ R, H = d^k*(E+d*R)

private theorem Lead.diff {i : Fin (q+1)} {d H E : MvPolynomial (Fin (q+1)) ℂ}
    (h : Lead d (k+1) H E) :
    Lead d k (chargedPartial i H) (((k+1:ℕ):MvPolynomial (Fin (q+1)) ℂ)*chargedPartial i d*E) := by
  obtain ⟨R,rfl⟩ := h
  refine ⟨((k+1:ℕ):MvPolynomial (Fin (q+1)) ℂ)*chargedPartial i d*R+
    chargedPartial i (E+d*R), ?_⟩
  rw [chargedPartial_mul,chargedB01Partial_pow,Nat.succ_sub_one,pow_succ]
  ring

private theorem Lead.low {i : Fin (q+1)} {d H E : MvPolynomial (Fin (q+1)) ℂ}
    (h : Lead d (k+1) H E) (A B : Polynomial ℂ) :
    Lead d k (chargedSecondRowAt i A B 0 H)
      (chargedLiftRow i B*((k+1:ℕ):MvPolynomial (Fin (q+1)) ℂ)*chargedPartial i d*E) := by
  obtain ⟨T,hT⟩ := h.diff (i:=i)
  obtain ⟨R,hR⟩ := h
  refine ⟨chargedLiftRow i A*(E+d*R)+chargedLiftRow i B*T, ?_⟩
  rw [chargedSecondRowAt_zero_C,chargedRowAt,hT,hR,pow_succ]
  ring

private theorem Lead.high {i : Fin (q+1)} {d H E : MvPolynomial (Fin (q+1)) ℂ}
    (h : Lead d (k+2) H E) (A B F : Polynomial ℂ) :
    Lead d k (chargedSecondRowAt i A B F H)
      (chargedLiftRow i F*((k+1:ℕ):MvPolynomial (Fin (q+1)) ℂ)*
        ((k+2:ℕ):MvPolynomial (Fin (q+1)) ℂ)*(chargedPartial i d)^2*E) := by
  obtain ⟨U,hU⟩ := (h.diff (i:=i)).diff (i:=i)
  obtain ⟨T,hT⟩ := h.diff (i:=i)
  obtain ⟨R,hR⟩ := h
  refine ⟨chargedLiftRow i A*d*(E+d*R)+chargedLiftRow i B*
    (((k+2:ℕ):MvPolynomial (Fin (q+1)) ℂ)*chargedPartial i d*E+d*T)+chargedLiftRow i F*U, ?_⟩
  rw [chargedSecondRowAt,chargedRowAt,hU,hT,hR,pow_succ d (k+1),pow_succ d k]
  ring

private theorem Lead.read {H E : MvPolynomial (Fin (q+2)) ℂ} (w : ℂ)
    (h : Lead (chargedDifference 0 1) k H E) :
    chargedPowerPairReduction (k+1) q w H = C (k.factorial:ℂ)*chargedPairSpecialize q w E := by
  obtain ⟨R,rfl⟩ := h
  have hne : (0 : Fin (q+2)) ≠ 1 := by exact Ne.symm one_ne_zero
  change chargedPairSpecialize q w (chargedPowerDiff 1 k _) = _
  rw [←chargedPairSpecialize_collapse,chargedPowerDiff_diagonal 0 1 hne k k le_rfl,
    if_pos rfl,map_mul,chargedPairSpecialize_C,chargedPairSpecialize_collapse]
  simp [chargedDifference,chargedPairSpecialize_X_one,chargedPairSpecialize_X_zero]

theorem face_low_high (k q : ℕ) (w : ℂ) (A B D E F : Polynomial ℂ)
    (H : MvPolynomial (Fin (q+2)) ℂ) :
    chargedPowerPairReduction (k+1) q w
      (chargedSecondRowAt 0 A B 0 (chargedSecondRowAt 1 D E F
        ((chargedDifference 0 1)^(k+3)*H))) =
    C (-((k+3).factorial:ℂ)*B.eval w*F.eval w)*chargedPairSpecialize q w H := by
  have hne : (0 : Fin (q+2)) ≠ 1 := Ne.symm one_ne_zero
  have h : Lead (chargedDifference 0 1) (k+3) ((chargedDifference 0 1)^(k+3)*H) H :=
    ⟨0,by simp⟩
  rw [((h.high (i:=1) D E F).low (i:=0) A B).read w,
    chargedPartial_difference_left 0 1 hne,chargedPartial_difference_right 0 1 hne,
    Nat.factorial_succ (k+2),Nat.factorial_succ (k+1),Nat.factorial_succ k]
  simp only [map_mul,map_natCast,map_neg,map_one,map_pow,Nat.cast_mul,
    chargedPairSpecialize_lift_zero,chargedPairSpecialize_lift_one]
  ring

theorem face_high_low (k q : ℕ) (w : ℂ) (A B F D E : Polynomial ℂ)
    (H : MvPolynomial (Fin (q+2)) ℂ) :
    chargedPowerPairReduction (k+1) q w
      (chargedSecondRowAt 0 A B F (chargedSecondRowAt 1 D E 0
        ((chargedDifference 0 1)^(k+3)*H))) =
    C (((k+3).factorial:ℂ)*E.eval w*F.eval w)*chargedPairSpecialize q w H := by
  have hne : (0 : Fin (q+2)) ≠ 1 := Ne.symm one_ne_zero
  have h : Lead (chargedDifference 0 1) (k+3) ((chargedDifference 0 1)^(k+3)*H) H :=
    ⟨0,by simp⟩
  rw [chargedSecondRowAt_commute 0 1 hne,((h.high (i:=0) A B F).low (i:=1) D E).read w,
    chargedPartial_difference_left 0 1 hne,chargedPartial_difference_right 0 1 hne,
    Nat.factorial_succ (k+2),Nat.factorial_succ (k+1),Nat.factorial_succ k]
  simp only [map_mul,map_natCast,map_neg,map_one,map_pow,Nat.cast_mul,
    chargedPairSpecialize_lift_zero,chargedPairSpecialize_lift_one]
  ring

end FQHEResearch.PowerQP

import FQHEResearch.ChargedSymbolicPairExtraction
import FQHEResearch.ChargedB01PowerRowCoordinates

namespace FQHEResearch
open MvPolynomial
open scoped Polynomial

/-- Ordinary power rule for the already checked actual differential
operator, with no restriction to monomials or to p=2. -/
theorem chargedB01Partial_pow {q : ℕ} (i : Fin (q+1))
    (H : MvPolynomial (Fin (q+1)) ℂ) (p : ℕ) :
    chargedPartial i (H^p)=(p : MvPolynomial (Fin (q+1)) ℂ)*
      H^(p-1)*chargedPartial i H := by
  induction p with
  | zero =>
    have h : chargedPartial i (1 : MvPolynomial (Fin (q+1)) ℂ)=0 := by
      simpa using chargedPartial_C i 1
    simp [h]
  | succ p ih =>
    rw [pow_succ,chargedPartial_mul,ih]
    cases p with
    | zero => simp
    | succ p => simp only [Nat.cast_succ,Nat.succ_sub_one,pow_succ]; ring

theorem chargedB01Partial_natCast {q : ℕ} (i : Fin (q+1)) (p : ℕ) :
    chargedPartial i (p : MvPolynomial (Fin (q+1)) ℂ)=0 := by
  simpa using chargedPartial_C i (p:ℂ)

theorem chargedPowerPairJet_left {q : ℕ} (i j : Fin (q+1)) (hne : i≠j)
    (p : ℕ) (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPartial i ((chargedDifference i j)^p*H)=
      -(p : MvPolynomial (Fin (q+1)) ℂ)*chargedDifference i j^(p-1)*H+
      chargedDifference i j^p*chargedPartial i H := by
  rw [chargedPartial_mul,chargedB01Partial_pow,chargedPartial_difference_left i j hne]
  ring

theorem chargedPowerPairJet_right {q : ℕ} (i j : Fin (q+1)) (hne : i≠j)
    (p : ℕ) (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPartial j ((chargedDifference i j)^p*H)=
      (p : MvPolynomial (Fin (q+1)) ℂ)*chargedDifference i j^(p-1)*H+
      chargedDifference i j^p*chargedPartial j H := by
  rw [chargedPartial_mul,chargedB01Partial_pow,chargedPartial_difference_right i j hne]
  ring

theorem chargedPowerPairJet_mixed {q : ℕ} (i j : Fin (q+1)) (hne : i≠j)
    (p : ℕ) (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPartial i (chargedPartial j ((chargedDifference i j)^p*H))=
      -(p : MvPolynomial (Fin (q+1)) ℂ)*((p-1:ℕ):MvPolynomial (Fin (q+1)) ℂ)*
        chargedDifference i j^(p-2)*H+
      (p : MvPolynomial (Fin (q+1)) ℂ)*chargedDifference i j^(p-1)*
        (chargedPartial i H-chargedPartial j H)+
      chargedDifference i j^p*chargedPartial i (chargedPartial j H) := by
  rw [chargedPowerPairJet_right i j hne]
  simp only [chargedPartial_add,chargedPartial_mul,chargedB01Partial_natCast,
    chargedB01Partial_pow,chargedPartial_difference_left i j hne,zero_mul,zero_add]
  have he : p-1-1=p-2 := by omega
  rw [he]
  ring

/-- Leading antisymmetric pair coefficient by exact divisibility.
The p=1 case has no derivative loss of order two; the same formula
uses p(p−1)=0 rather than a negative exponent. -/
theorem chargedPowerPair_quotient_extract {q : ℕ} (i j : Fin (q+1)) (hne : i≠j)
    (p : ℕ) (hp : 1≤p)
    (A₁ B₁ A₂ B₂ : Polynomial ℂ) (H : MvPolynomial (Fin (q+1)) ℂ) :
    ∃ Q : MvPolynomial (Fin (q+1)) ℂ,
      chargedRowAt i A₁ B₁ (chargedRowAt j A₂ B₂ ((chargedDifference i j)^p*H))-
      chargedRowAt i A₂ B₂ (chargedRowAt j A₁ B₁ ((chargedDifference i j)^p*H)) =
        chargedDifference i j^(p-1)*Q ∧
      rename (chargedCollapse i j) Q =
        (C (2*(p:ℂ))*(chargedLiftRow i A₁*chargedLiftRow i B₂-
          chargedLiftRow i A₂*chargedLiftRow i B₁)+
         C ((p:ℂ)*((p:ℂ)-1))*(chargedLiftRow i B₁.derivative*chargedLiftRow i B₂-
          chargedLiftRow i B₂.derivative*chargedLiftRow i B₁))*rename (chargedCollapse i j) H := by
  let d := chargedDifference i j
  let A := chargedLiftRow i A₁*chargedLiftRow j A₂-chargedLiftRow i A₂*chargedLiftRow j A₁
  let Y := chargedLiftRow i A₁*chargedLiftRow j B₂-chargedLiftRow i A₂*chargedLiftRow j B₁
  let Xc := chargedLiftRow i B₁*chargedLiftRow j A₂-chargedLiftRow i B₂*chargedLiftRow j A₁
  let B := chargedLiftRow i B₁*chargedLiftRow j B₂-chargedLiftRow i B₂*chargedLiftRow j B₁
  have hB : rename (chargedCollapse i j) B=0 := by
    dsimp [B]
    simp only [map_sub,map_mul,chargedLiftRow_rename,chargedCollapse,if_pos rfl,if_neg hne,if_true]
    ring
  obtain ⟨E,hE⟩ := chargedDifference_dvd_of_rename_zero i j B hB
  have hD : rename (chargedCollapse i j) d=0 := by
    simp [d,chargedDifference,chargedCollapse,hne]
  have hE' : rename (chargedCollapse i j) E =
      rename (chargedCollapse i j) (chargedPartial j B) := by
    rw [hE,chargedPartial_mul,chargedPartial_difference_right i j hne,map_add,map_mul,map_one]
    rw [map_mul]
    change _=1*rename (chargedCollapse i j) E+
      rename (chargedCollapse i j) d*rename (chargedCollapse i j) (chargedPartial j E)
    rw [hD]
    ring
  let M := MvPolynomial (Fin (q+1)) ℂ
  let Q := d*(A*H+Y*chargedPartial j H+Xc*chargedPartial i H+
      B*chargedPartial i (chargedPartial j H))+
    (p:M)*((Y-Xc)*H+B*(chargedPartial i H-chargedPartial j H))-
      (p:M)*((p-1:ℕ):M)*E*H
  refine ⟨Q,?_,?_⟩
  · rw [chargedRowAt_pair_expand i j hne,chargedRowAt_pair_expand i j hne,
      chargedPowerPairJet_mixed i j hne,chargedPowerPairJet_left i j hne,chargedPowerPairJet_right i j hne]
    calc
      _ = d^p*(A*H+Y*chargedPartial j H+Xc*chargedPartial i H+
          B*chargedPartial i (chargedPartial j H))+
        (p:M)*d^(p-1)*((Y-Xc)*H+B*(chargedPartial i H-chargedPartial j H))-
        (p:M)*((p-1:ℕ):M)*d^(p-2)*B*H := by
        dsimp [A,Y,Xc,B,d]
        ring
      _ = d^(p-1)*Q := by
        unfold Q
        have hEd : B = d*E := hE
        rw [hEd]
        cases p with
        | zero => omega
        | succ k =>
          cases k with
          | zero => simp [M] <;> ring
          | succ k =>
            have hsub : k+1+1-2=k := by omega
            simp only [hsub,Nat.succ_sub_one,Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
            ring
  · unfold Q
    simp only [map_add,map_sub,map_mul,map_natCast,hD,hB,zero_mul,mul_zero,zero_add,add_zero,hE']
    simp only [Y,Xc,B,chargedPartial_sub,chargedPartial_mul,
      chargedPartial_lift_other j i hne,chargedPartial_lift_same,zero_mul,zero_add,
      map_sub,map_mul,chargedLiftRow_rename,chargedCollapse,if_pos rfl,if_neg hne,if_true]
    rw [Nat.cast_sub hp]
    simp only [map_mul,map_sub,map_natCast,map_one,map_ofNat]
    ring

end FQHEResearch

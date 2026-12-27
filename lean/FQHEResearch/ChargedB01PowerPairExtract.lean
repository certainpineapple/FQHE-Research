import FQHEResearch.ChargedB01PowerPairJets
import FQHEResearch.ChargedPairSpecialization

namespace FQHEResearch
open MvPolynomial

/-- Exact repeated derivative before diagonal restriction. At p=1
this is the identity extraction, not a first derivative. -/
noncomputable def chargedPowerDiff {q : ℕ} (j : Fin (q+1)) :
    ℕ→MvPolynomial (Fin (q+1)) ℂ→MvPolynomial (Fin (q+1)) ℂ
  | 0,H=>H
  | r+1,H=>chargedPowerDiff j r (chargedPartial j H)

theorem chargedPowerDiff_add {q : ℕ} (j : Fin (q+1)) (r : ℕ)
    (H K : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPowerDiff j r (H+K)=chargedPowerDiff j r H+chargedPowerDiff j r K := by
  induction r generalizing H K with
  | zero => rfl
  | succ r ih => simp only [chargedPowerDiff,chargedPartial_add,ih]

theorem chargedPowerDiff_Cmul {q : ℕ} (j : Fin (q+1)) (r : ℕ)
    (c : ℂ) (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPowerDiff j r (C c*H)=C c*chargedPowerDiff j r H := by
  induction r generalizing H with
  | zero => rfl
  | succ r ih =>
    simp only [chargedPowerDiff,chargedPartial_mul,chargedPartial_C,zero_mul,zero_add,ih]

/-- The first nonzero diagonal derivative of a genuine difference
power is its factorial times the quotient, with all lower jets zero. -/
theorem chargedPowerDiff_diagonal {q : ℕ} (i j : Fin (q+1)) (hne : i≠j)
    (r k : ℕ) (hrk : r≤k) (H : MvPolynomial (Fin (q+1)) ℂ) :
    rename (chargedCollapse i j)
      (chargedPowerDiff j r ((chargedDifference i j)^k*H)) =
      if r=k then C (k.factorial:ℂ)*rename (chargedCollapse i j) H else 0 := by
  have hd : rename (chargedCollapse i j) (chargedDifference i j)=0 := by
    simp [chargedDifference,chargedCollapse,hne]
  induction r generalizing k H with
  | zero =>
    cases k with
    | zero => simp [chargedPowerDiff]
    | succ k => simp [chargedPowerDiff,map_mul,map_pow,hd]
  | succ r ih =>
    have hk : 1≤k := by omega
    simp only [chargedPowerDiff,chargedPowerPairJet_right i j hne]
    have he : (k : MvPolynomial (Fin (q+1)) ℂ)*chargedDifference i j^(k-1)*H =
        C (k:ℂ)*(chargedDifference i j^(k-1)*H) := by
      simp only [map_natCast]
      ring
    rw [he,chargedPowerDiff_add,chargedPowerDiff_Cmul,map_add,map_mul,rename_C,
      ih (k-1) (by omega) H,ih k (by omega) (chargedPartial j H)]
    by_cases hh : r+1=k
    · have he : r=k-1 := by omega
      have hne' : r≠k := by omega
      simp only [if_pos he,if_neg hne',if_pos hh,add_zero]
      have hfac : (k:ℂ)*((k-1).factorial:ℂ)=(k.factorial:ℂ) := by
        cases k with
        | zero => omega
        | succ k => simp [Nat.factorial_succ]
      rw [←mul_assoc,←map_mul,hfac]
    · have hne1 : r≠k-1 := by omega
      have hne2 : r≠k := by omega
      simp [hh,hne1,hne2]

/-- Repeated derivative extraction of the actual antisymmetric
physical pair, now with the factorial visible. Divide by (p−1)!
if raw Taylor coefficient rather than derivative is desired. -/
theorem chargedPowerPair_diagonal_extract {q : ℕ} (i j : Fin (q+1)) (hne : i≠j)
    (p : ℕ) (hp : 1≤p) (A₁ B₁ A₂ B₂ : Polynomial ℂ)
    (H : MvPolynomial (Fin (q+1)) ℂ) :
    rename (chargedCollapse i j) (chargedPowerDiff j (p-1)
      (chargedRowAt i A₁ B₁ (chargedRowAt j A₂ B₂ ((chargedDifference i j)^p*H))-
        chargedRowAt i A₂ B₂ (chargedRowAt j A₁ B₁ ((chargedDifference i j)^p*H)))) =
      C ((p-1).factorial:ℂ)*
        ((C (2*(p:ℂ))*(chargedLiftRow i A₁*chargedLiftRow i B₂-
          chargedLiftRow i A₂*chargedLiftRow i B₁)+
          C ((p:ℂ)*((p:ℂ)-1))*(chargedLiftRow i B₁.derivative*chargedLiftRow i B₂-
          chargedLiftRow i B₂.derivative*chargedLiftRow i B₁))*
          rename (chargedCollapse i j) H) := by
  obtain ⟨Q,hQ,hv⟩ := chargedPowerPair_quotient_extract i j hne p hp A₁ B₁ A₂ B₂ H
  rw [hQ,chargedPowerDiff_diagonal i j hne _ _ le_rfl Q,if_pos rfl,hv]

end FQHEResearch

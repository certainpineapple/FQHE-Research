import FQHEResearch.JainA05DetectorEndpoints
import FQHEResearch.ChargedPairCenterStep

namespace FQHEResearch.JainA05Detector
open MvPolynomial Equiv JainA02RelativeIdeal JainA05RankStability.Exterior JainA05LocalRows JainA05RowSweep JainA05RowProducts JainA02OperatorDeterminant

variable {q p : ℕ}

noncomputable def factor (w : ℂ) (n : ℕ) : Polynomial ℂ :=
  (Polynomial.X - Polynomial.C w)^n

noncomputable def dedicated (p : ℕ) (w : ℂ) (r : Polynomial ℂ) : Polynomial ℂ :=
  factor w (ell p) * r

/-- Row (0, R/p) in the convention where the second entry multiplies ∂. -/
noncomputable def prime (p : ℕ) (g : Polynomial ℂ) : Row :=
  (0, Polynomial.C (p:ℂ)⁻¹ * g)

theorem lift_factor (w : ℂ) (n : ℕ) (i : Fin (q+1)) :
    chargedLiftRow i (factor w n) = (X i-C w)^n := by
  simp [chargedLiftRow,factor,Polynomial.eval₂_pow,Polynomial.eval₂_sub]

def High (p : ℕ) (w : ℂ) (r : Row) : Prop :=
  factor w (p+1) ∣ r.1 ∧ factor w (p+1) ∣ r.2

theorem high_sweep {w : ℂ} {r : Fin (q+1) → Row} {i : Fin (q+1)}
    (h : High p w (r i)) (z : Fin (q+1) → ℂ) (hz : z i = w)
    (d : Exp q) (hd : d i ≤ p) (H : P q) : coeff d (shift z (sweepRows H r)) = 0 := by
  obtain ⟨⟨f,hf⟩,⟨g,hg⟩⟩ := h
  rw [sweep_head i,localRow_apply,chargedRowAt,hf,hg,chargedLiftRow_mul,
    chargedLiftRow_mul,lift_factor,mul_assoc,mul_assoc,← mul_add,map_mul,
    ← hz,map_pow,shift_diff]
  exact high_coeff _ _ _ (by omega)

theorem dedicated_pair (hp : 1 ≤ p) (w : ℂ) (r : Polynomial ℂ)
    (H : P (q+2)) :
    let R := dedicated p w r
    let F := (chargedDifference (0 : Fin (q+3)) 1)^p * H
    localRow (E R) 0 (localRow (prime p R) 1 F) -
      localRow (prime p R) 0 (localRow (E R) 1 F) =
    lowest p w * (chargedLiftRow 0 r * chargedLiftRow 1 r *
      (C (p:ℂ)⁻¹ * (2 * (p : P (q+2)) * H + (X 1-X 0) *
        (chargedPartial 1 H - chargedPartial 0 H)))) := by
  have hne : (0 : Fin (q+3)) ≠ 1 := by simp
  have hz (i : Fin (q+3)) : chargedLiftRow i 0 = 0 := by simp [chargedLiftRow]
  dsimp only
  simp only [localRow_apply,chargedRowAt,E,prime,hz,zero_mul,zero_add,add_zero,
    chargedPartial_mul,chargedPartial_lift_other _ _ hne.symm,
    chargedPowerPairJet_left _ _ hne,chargedPowerPairJet_right _ _ hne]
  simp only [dedicated,chargedLiftRow_mul,chargedLiftRow_C,lift_factor]
  unfold lowest chargedDifference
  have hh : (X 1 - X 0 : P (q+2)) ^ p =
      (X 1-X 0)^(p-1) * (X 1-X 0) := by rw [← pow_succ,Nat.sub_add_cancel hp]
  rw [hh]
  ring

/-- (A.6) for either endpoint, including p=1. Terms differentiating
an external factor still carry the full difference power and drop out. -/
theorem dedicated_read (hp : 1 ≤ p) (τ : Perm (Fin 3)) (w : ℂ)
    (z : Fin (q+1) → ℂ) (d : Exp q) (r : Polynomial ℂ) (H : P (q+2)) :
    let R := dedicated p w r
    let F := (chargedDifference (0 : Fin (q+3)) 1)^p * H
    atPair (leftOrder p τ) (rightOrder p τ) w z d
      (localRow (E R) 0 (localRow (prime p R) 1 F) -
       localRow (prime p R) 0 (localRow (E R) 1 F)) =
      (edge p τ * 2 * (r.eval w)^2) *
        coeff d (shift z (chargedPairSpecialize (q+1) w H)) := by
  dsimp only
  rw [dedicated_pair hp,atPair_leading]
  have h : (p:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hp
  simp only [map_mul,map_add,map_sub,map_natCast,map_ofNat,chargedPairSpecialize_C,
    chargedPairSpecialize_lift_zero,chargedPairSpecialize_lift_one,
    chargedPairSpecialize_X_zero,chargedPairSpecialize_X_one,sub_self,zero_mul,add_zero,
    shift_C]
  rw [← map_natCast (C (σ:=Fin (q+1)) (R:=ℂ)),← map_ofNat (C (σ:=Fin (q+1)) (R:=ℂ)) 2]
  simp only [mul_assoc,coeff_C_mul]
  field_simp
  ring

end FQHEResearch.JainA05Detector

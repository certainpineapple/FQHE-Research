import FQHEResearch.ChargedB02QPSphere
import FQHEResearch.ChargedB02QHSphere

namespace FQHEResearch.PowerQP
open MvPolynomial

/-!
For p ≥ 3 we use a different coefficient from the symmetric directional
coefficient in B.5–B.11. First take p−3 derivatives in slot 1 and set
slots 0,1 to w. This forces the first two rows to spend three derivatives
on their mutual zero. Then take 2p derivatives in the remaining slot and
set it to w. The last coefficient has one possible derivative of the
spectator. Its two contributions will cancel by alternation.
-/

noncomputable def headRead (k q : ℕ) (w : ℂ) :
    MvPolynomial (Fin (q+1)) ℂ →ₗ[ℂ] MvPolynomial (Fin q) ℂ where
  toFun H := chargedResidueHeadSpecialize q w (chargedPowerDiff 0 k H)
  map_add' H K := by simp only [chargedPowerDiff_add,map_add]
  map_smul' c H := by
    simp only [Algebra.smul_def,RingHom.id_apply,MvPolynomial.algebraMap_eq,
      chargedPowerDiff_Cmul,map_mul,chargedResidueHeadSpecialize_C]

theorem headRead_Cmul (k q : ℕ) (w c : ℂ)
    (H : MvPolynomial (Fin (q+1)) ℂ) :
    headRead k q w (C c*H) = C c*headRead k q w H := by
  change chargedResidueHeadSpecialize q w (chargedPowerDiff 0 k (C c*H)) = _
  rw [chargedPowerDiff_Cmul,map_mul,chargedResidueHeadSpecialize_C]
  rfl

theorem headRead_succ (k q : ℕ) (w : ℂ) (H : MvPolynomial (Fin (q+1)) ℂ) :
    headRead (k+1) q w H = headRead k q w (chargedPartial 0 H) := rfl

theorem headDiff (k q : ℕ) (w : ℂ) (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPartial 0 ((X 0-C w)^(k+1)*H) =
      C ((k+1:ℕ):ℂ)*((X 0-C w)^k*H)+(X 0-C w)^(k+1)*chargedPartial 0 H := by
  simp only [chargedPartial_mul,chargedB01Partial_pow,chargedPartial_sub,
    chargedPartial_X,chargedPartial_C,if_true,sub_zero,Nat.succ_sub_one,
    map_natCast,mul_one,mul_assoc]

theorem headRead_pow (k r q : ℕ) (w : ℂ) (H : MvPolynomial (Fin (q+1)) ℂ)
    (hr : r ≤ k) :
    headRead r q w ((X 0-C w)^k*H) =
      if r=k then C (k.factorial:ℂ)*chargedResidueHeadSpecialize q w H else 0 := by
  induction r generalizing k H with
  | zero =>
    change chargedResidueHeadSpecialize q w _ = _
    cases k <;> simp [chargedPowerDiff,chargedResidueHeadSpecialize_X_zero,chargedResidueHeadSpecialize_C]
  | succ r ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [headRead_succ,headDiff,map_add,headRead_Cmul,ih k H (by omega),
        ih (k+1) (chargedPartial 0 H) (by omega),if_neg (by omega : r ≠ k+1)]
      by_cases he : r=k
      · subst r
        simp only [if_true,add_zero,Nat.factorial_succ,Nat.cast_mul,map_mul,mul_assoc]
      · simp [he]

theorem headRead_next (k q : ℕ) (w : ℂ) (H : MvPolynomial (Fin (q+1)) ℂ) :
    headRead (k+1) q w ((X 0-C w)^k*H) =
      C ((k+1).factorial:ℂ)*chargedResidueHeadSpecialize q w (chargedPartial 0 H) := by
  induction k generalizing H with
  | zero =>
    rw [headRead_succ,pow_zero,one_mul]
    simp only [Nat.factorial_succ,Nat.factorial_zero,zero_add,one_mul,Nat.cast_one,map_one,one_mul]
    rfl
  | succ k ih =>
    rw [headRead_succ,headDiff,map_add,headRead_Cmul,ih,
      headRead_pow (k+1) (k+1) q w _ le_rfl,if_pos rfl,Nat.factorial_succ (k+1)]
    simp only [Nat.cast_mul,map_mul,map_natCast,Nat.cast_succ,map_add,map_one]
    ring

theorem headLift (q : ℕ) (w : ℂ) (A : Polynomial ℂ) :
    chargedResidueHeadSpecialize q w (chargedLiftRow 0 A) = C (A.eval w) := by
  induction A using Polynomial.induction_on' with
  | add p r hp hr => simp only [chargedLiftRow_add,map_add,hp,hr,Polynomial.eval_add]
  | monomial n c =>
    simp [chargedLiftRow,Polynomial.eval₂_monomial,Polynomial.eval_monomial,
      chargedResidueHeadSpecialize_X_zero,map_mul,map_pow,chargedResidueHeadSpecialize_C]

theorem headRead_row (k q : ℕ) (w : ℂ) (A B : Polynomial ℂ)
    (H : MvPolynomial (Fin (q+1)) ℂ) :
    headRead (k+1) q w (chargedRowAt 0 A B ((X 0-C w)^(k+1)*H)) =
      C ((k+1).factorial:ℂ) *
      (C (A.eval w + ((k+1:ℕ):ℂ)*B.derivative.eval w)*chargedResidueHeadSpecialize q w H +
        C (((k+2:ℕ):ℂ)*B.eval w)*chargedResidueHeadSpecialize q w (chargedPartial 0 H)) := by
  have he : chargedRowAt 0 A B ((X 0-C w)^(k+1)*H) =
      (X 0-C w)^(k+1)*(chargedLiftRow 0 A*H) +
      (C ((k+1:ℕ):ℂ)*((X 0-C w)^k*(chargedLiftRow 0 B*H))+
        (X 0-C w)^(k+1)*(chargedLiftRow 0 B*chargedPartial 0 H)) := by
    rw [chargedRowAt,headDiff]
    ring
  rw [he,map_add,map_add,headRead_Cmul,headRead_next,
    headRead_pow (k+1) (k+1) q w _ le_rfl,headRead_pow (k+1) (k+1) q w _ le_rfl,
    if_pos rfl,if_pos rfl,chargedPartial_mul,chargedPartial_lift_same]
  simp only [map_add,map_mul,headLift,map_one,map_natCast,Nat.cast_succ]
  ring

end FQHEResearch.PowerQP

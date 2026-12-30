import FQHEResearch.ChargedC01Packet
import FQHEResearch.ChargedDeltaHeadFactor

/-! Product factors at a fixed marked electron. Only one electron
derivative is needed here. All other rows act after the cancellation. -/

open MvPolynomial
namespace FQHEResearch.ChargedC01
open JainA02RelativeIdeal
noncomputable section

variable {r q : ℕ} {i j : Fin r} {x : Fin (q+1) → ℂ} {t : Args r}

def shift (p : ℕ) (t u : Args r) (a : Fin (q+1)) (j : Fin r) : P q :=
  X a - C (t j - p * u j)

def factor (p : ℕ) (t u : Args r) (a : Fin (q+1)) (m : Option (Fin r)) (j : Fin r) :=
  if m = some j then 1 else shift p t u a j

theorem marked_bond (p : ℕ) (hx : x 0 = t i) (hj : j ≠ i) :
    AtMark i x (fun u => shift p t u 0 j * C (bond p t u i j)) := by
  have hd (u : Args r) : chargedPartial 0 (shift p t u (0 : Fin (q+1)) j) = 1 := by
    rw [shift,chargedPartial_sub,chargedPartial_C,chargedPartial_X,if_pos rfl,sub_zero]
  simp only [AtMark,chargedPartial_mul,hd,chargedPartial_C,mul_zero,add_zero,one_mul]
  simp only [shift,map_mul,map_sub,eval_C,eval_X,hx]
  exact bond_flat p t hj

theorem marked_pair (p : ℕ) (hx : x 0 = t i) (b : Fin q) :
    AtMark i x (fun u => chargedDifference 0 b.succ ^ p * shift p t u b.succ i) := by
  have hz (u : Args r) : chargedPartial 0 (shift p t u b.succ i) = 0 := by
    rw [shift,chargedPartial_sub,chargedPartial_C,chargedPartial_X,if_neg (Fin.succ_ne_zero b),sub_zero]
  simp only [AtMark,chargedPowerPairJet_left _ _ (Fin.succ_ne_zero b).symm,hz,mul_zero,add_zero]
  simp only [
    chargedDifference,shift,map_mul,map_sub,map_pow,map_neg,map_natCast,eval_X,eval_C,hx]
  simp_rw [show ∀ u : Args r, x b.succ - (t i - p*u i) = (x b.succ - t i) + p*u i
    from fun u => by ring]
  exact jastrow_flat p i _

theorem marked_one : AtMark i x (fun _ => 1) := by
  have h0 : chargedPartial 0 (1 : P q) = 0 := by simpa using chargedPartial_C (q:=q) 0 1
  simp only [AtMark,h0,map_one,map_zero]
  exact (free_const _).flat

theorem marked_other (p : ℕ) (t : Args r) (hj : j ≠ i) (b : Fin q) (m : Option (Fin r)) :
    AtMark i x (fun u => factor p t u b.succ m j) := by
  by_cases h : m = some j
  · simp only [factor,if_pos h]
    exact marked_one
  simp only [AtMark,factor,if_neg h,shift,chargedPartial_sub,chargedPartial_X,chargedPartial_C,
    if_neg (Fin.succ_ne_zero b),sub_zero,map_zero,map_sub,eval_X,eval_C]
  exact ((free_const _).sub ((free_const _).sub ((free_const _).mul (free_arg hj)))).flat

theorem marked_tail (p : ℕ) :
    AtMark i x (fun _ => rename Fin.succ (chargedVandermonde (q:=q) ^ p)) := by
  have h (a : MvPolynomial (Fin q) ℂ) : chargedPartial 0 (rename Fin.succ a) = 0 := by
    induction a using MvPolynomial.induction_on with
    | C c => rw [rename_C,chargedPartial_C]
    | add a b ha hb => rw [map_add,chargedPartial_add,ha,hb,add_zero]
    | mul_X a b ha =>
      simp [chargedPartial_mul,ha,chargedPartial_X]
  simp only [AtMark,h,map_zero]
  exact (free_const _).flat

end
end FQHEResearch.ChargedC01

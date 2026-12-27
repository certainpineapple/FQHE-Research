import Mathlib.Tactic.FinCases
import FQHEResearch.JainA05DetectorCoeff

namespace FQHEResearch.JainA05Detector
open MvPolynomial Equiv JainA02RelativeIdeal JainA05RankStability.Exterior

variable {q p : ℕ}

theorem first_endpoint (n : ℕ) (d : Exp q) (F : P (q+2)) :
    coeff ((d.cons n).cons 0) ((X 1-X 0)^n * F) = coeff ((d.cons 0).cons 0) F := by
  have hd : X 0 ∣ ((X 1-X 0)^n - (X 1)^n : P (q+2)) := by
    apply dvd_trans _ (sub_dvd_pow_sub_pow _ _ _)
    rw [sub_right_comm,sub_self,zero_sub]
    simp
  obtain ⟨G,hG⟩ := hd
  rw [sub_eq_iff_eq_add.mp hG,add_mul,coeff_add,mul_assoc,coeff_X_mul',
    if_neg (by simp),zero_add]
  simpa using strip_pair 0 0 0 n d F

theorem second_endpoint (n : ℕ) (d : Exp q) (F : P (q+2)) :
    coeff ((d.cons 0).cons n) ((X 1-X 0)^n * F) =
      (-1:ℂ)^n * coeff ((d.cons 0).cons 0) F := by
  have hd : X 1 ∣ ((X 1-X 0)^n - (-X 0)^n : P (q+2)) := by
    apply dvd_trans _ (sub_dvd_pow_sub_pow _ _ _)
    rw [sub_neg_eq_add,sub_add_cancel]
  obtain ⟨G,hG⟩ := hd
  have hd' : (1 : Fin (q+3)) ∉ ((d.cons 0).cons n).support := by
    rw [Finsupp.mem_support_iff,← Fin.succ_zero_eq_one,Finsupp.cons_succ,Finsupp.cons_zero]
    simp
  rw [sub_eq_iff_eq_add.mp hG,add_mul,coeff_add,mul_assoc,coeff_X_mul',
    if_neg hd',zero_add,neg_eq_neg_one_mul,mul_pow,mul_assoc]
  rw [show (-1 : P (q+2)) ^ n = C ((-1:ℂ)^n) by simp,coeff_C_mul]
  congr 1
  simpa using strip_pair 0 0 n 0 d F

noncomputable def lowest (p : ℕ) (w : ℂ) : P (q+2) :=
  (X 0-C w)^ell p * (X 1-C w)^ell p * (X 1-X 0)^(p-1)

theorem lowest_shift (p : ℕ) (w : ℂ) (z : Fin (q+1) → ℂ) :
    shift (prepend w w z) (lowest p w) =
      X 0^ell p * X 1^ell p * (X 1-X 0)^(p-1) := by
  simp [lowest]

noncomputable def edge (p : ℕ) (τ : Perm (Fin 3)) : ℂ :=
  if p = 1 ∨ τ 0 = 0 then ((Perm.sign τ : ℤ) : ℂ)^(p-1) else 0

def leftOrder (p : ℕ) (τ : Perm (Fin 3)) := order p (τ 1)
def rightOrder (p : ℕ) (τ : Perm (Fin 3)) := order p (τ 2)

theorem atPair_leading (p : ℕ) (τ : Perm (Fin 3)) (w : ℂ) (z : Fin (q+1) → ℂ)
    (d : Exp q) (F : P (q+2)) :
    atPair (leftOrder p τ) (rightOrder p τ) w z d (lowest p w * F) =
      edge p τ * coeff d (shift z (chargedPairSpecialize (q+1) w F)) := by
  rw [← atPair_zero]
  change coeff ((d.cons _).cons _) (shift (prepend w w z) (_ * _)) =
    _ * coeff ((d.cons 0).cons 0) (shift (prepend w w z) _)
  rw [map_mul,lowest_shift,mul_assoc (_ * _) (_ ^ (p-1))]
  generalize shift (prepend w w z) F = G
  by_cases hp : p = 1
  · subst p
    have ho (j : Fin 3) : order 1 j = 0 := by simp [order,ell]
    simp [leftOrder,rightOrder,ho,ell,edge]
  have hs : swap (1:Fin 3) 2 0 = 0 := by decide
  by_cases ht : τ 0 = 0
  · have hd : τ = 1 ∨ τ = swap 1 2 := by
      have h₁ := τ.injective.ne (by decide : (0:Fin 3) ≠ 1)
      have h₂ := τ.injective.ne (by decide : (0:Fin 3) ≠ 2)
      have h₃ := τ.injective.ne (by decide : (1:Fin 3) ≠ 2)
      by_cases h : τ 1 = 1
      · left; ext i; fin_cases i <;> simp <;> omega
      · right; ext i; fin_cases i <;> simp [hs] <;> omega
    rcases hd with rfl | rfl
    · simpa [leftOrder,rightOrder,order,edge] using
        (strip_pair 0 (p-1) (ell p) (ell p) d ((X 1-X 0)^(p-1) * G)).trans
          (first_endpoint (p-1) d G)
    · simpa [leftOrder,rightOrder,order,edge,hs,Perm.sign_swap (by decide : (1:Fin 3) ≠ 2)]
        using (strip_pair (p-1) 0 (ell p) (ell p) d ((X 1-X 0)^(p-1) * G)).trans
          (second_endpoint (p-1) d G)
  · rw [edge,if_neg (not_or.mpr ⟨hp,ht⟩),zero_mul]
    obtain ⟨i,hi⟩ := τ.surjective 0
    rw [mul_assoc]
    fin_cases i
    · exact (ht hi).elim
    · apply high_coeff
      change τ 1 = 0 at hi
      simp [leftOrder,hi,order,ell,hp]
    · rw [mul_left_comm]
      apply high_coeff
      change ((d.cons _).cons _) (Fin.succ 0) < _
      rw [Finsupp.cons_succ,Finsupp.cons_zero]
      change τ 2 = 0 at hi
      simp [rightOrder,hi,order,ell,hp]

end FQHEResearch.JainA05Detector

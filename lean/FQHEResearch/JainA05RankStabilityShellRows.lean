import FQHEResearch.JainA05RankStabilityShear

/-! Paper I, §11. The Slater rows in the physical determinant
and the ordered basis of Eq. (min:ebase). -/

open Polynomial
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainOrderedParticle JainElectronicGlobalChain

variable {t : ℕ}

private def label (b : Fin (t+1) × Bool) : Fin (2*(t+1)) :=
  ⟨if b.2 then (if b.1.val < t then b.1.val else 2*t+1) else t+b.1.val, by
    split_ifs <;> omega⟩

private theorem label_inj : Function.Injective (label (t:=t)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have hv := congrArg Fin.val h
  cases b <;> cases c <;>
    simp only [label, Bool.false_eq_true, if_false, if_true] at hv <;>
    simp [Fin.ext_iff]
  all_goals try split_ifs at hv
  all_goals omega

noncomputable def shellLabel (t : ℕ) : (Fin (t+1) × Bool) ≃ Fin (2*(t+1)) :=
  Equiv.ofBijective label (Fintype.bijective_iff_injective_and_card _ |>.mpr
    ⟨label_inj,by simp [Nat.mul_comm]⟩)

def isUpper (b : Fin (t+1) × Bool) : Bool := b.2 && decide (b.1.val < t)

def nextLower (b : Fin (t+1) × Bool) : Fin (t+1) × Bool :=
  (⟨min (b.1.val+1) t, by omega⟩,false)

noncomputable def amp (t p : ℕ) : ℂ := ((p*(2*(t+1)-1)+(t+1) : ℕ) : ℂ)

theorem amp_ne_zero (t p : ℕ) : amp t p ≠ 0 := by
  unfold amp
  exact_mod_cast (show p*(2*(t+1)-1)+(t+1) ≠ 0 by omega)

theorem amp_phys (t p : ℕ) : amp t p = (physicalM (t+1) p : ℂ) + 2 := by
  unfold amp physicalM
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2*(t+1))]
  push_cast
  ring

noncomputable def shellRow (p : ℕ) (b : Fin (t+1) × Bool) : Row :=
  clearedPair p (2*(t+1)-1) 0 (shellLabel t b)

theorem shell_lower (p : ℕ) (j : Fin (t+1)) :
    shellRow p (j,false) = (derivative (X^j.val), X^j.val) := by
  change clearedPair p (2*(t+1)-1) 0 (label (j,false)) = _
  simp only [clearedPair, label, Bool.false_eq_true, if_false]
  rw [if_neg (by omega : ¬t+j.val+1 < t+1), if_neg (by omega : t+j.val+1 ≠ 2*(t+1)),
    show t+j.val+1-(t+1) = j.val by omega]
  cases j with
  | mk j hj => cases j <;> simp [shiftedD, derivative_X_pow]

theorem shell_upper (p : ℕ) (j : Fin (t+1)) (hj : j.val < t) :
    shellRow p (j,true) = (X^j.val,0) := by
  change clearedPair p (2*(t+1)-1) 0 (label (j,true)) = _
  simp [clearedPair, label, hj]

theorem shell_top (p : ℕ) (j : Fin (t+1)) (hj : ¬j.val < t) :
    shellRow p (j,true) = (C ((p*(2*(t+1)-1) : ℕ) : ℂ)*X^t, -X^(t+1)) := by
  change clearedPair p (2*(t+1)-1) 0 (label (j,true)) = _
  simp only [clearedPair, label, if_true, if_neg hj]
  rw [if_neg (by omega : ¬2*t+1+1 < t+1), if_pos (by omega : 2*t+1+1 = 2*(t+1)),
    Nat.add_sub_cancel]

end FQHEResearch.JainA05RankStability.Exterior

import FQHEResearch.StaticD01Physical
import FQHEResearch.ChargedComponentRecovery
import FQHEResearch.ChargedComponentQuotientResidueZero

/-! One homogeneous Vandermonde multiplication, with exact degree bookkeeping. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ
abbrev Color (n : ℕ) := Fin n → Fin 2
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def raiseIndex (π : Perm (q+1)) (r : Fin (q+1) → Label m) :
    Fin (q+1) → Label (q+m) :=
  fun i => ((r i).1, ⟨(π i).val + (r i).2.val, by omega⟩)

def signC (π : Perm n) := ((Equiv.Perm.sign π : ℤ) : ℂ)

def J (q m : ℕ) : Table (q+1) m →ₗ[ℂ] Table (q+1) (q+m) where
  toFun T := ∑ π : Perm (q+1), ∑ r, (signC π * T r) • (Pi.single (raiseIndex π r) 1 : Table (q+1) (q+m))
  map_add' x y := by simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' k x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul,
      mul_left_comm]

variable {R : Type*} [CommRing R] [Algebra ℂ R]

def delta (a b : Fin (q+1) → R) : R :=
  ∑ π : Perm (q+1), signC π • ∏ i, a i ^ (q - (π i).val) * b i ^ (π i).val

theorem expand_single (a b c d : Fin n → R) (r : Fin n → Label m) :
    expand m a b c d (Pi.single r 1) =
      ∏ i, orbital (a i) (b i) (c i) (d i) (r i) := by
  classical
  change (∑ t, (Pi.single r 1 : Table n m) t •
    ∏ i, orbital (a i) (b i) (c i) (d i) (t i)) = _
  rw [Finset.sum_eq_single r]
  · simp
  · intro t _ ht
    simp [Pi.single_eq_of_ne ht]
  · simp

theorem expand_J (a b c d : Fin (q+1) → R) (T : Table (q+1) m) :
    expand (q+m) a b c d (J q m T) = delta a b * expand m a b c d T := by
  change expand (q+m) a b c d
      (∑ π : Perm (q+1), ∑ r, (signC π * T r) • (Pi.single (raiseIndex π r) 1 : Table (q+1) (q+m))) =
    delta a b * ∑ r, T r • ∏ i, orbital (a i) (b i) (c i) (d i) (r i)
  rw [delta, Finset.sum_mul]
  simp only [map_sum, map_smul, expand_single, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_smul, smul_mul_assoc, mul_smul_comm, ← Finset.prod_mul_distrib]
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  have h : q + m + 1 - ((π i).val + (r i).2.val) =
      (q - (π i).val) + (m + 1 - (r i).2.val) := by omega
  simp only [orbital, raiseIndex, h, pow_add]
  ring

end
end FQHEResearch.StaticD02

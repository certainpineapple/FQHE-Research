import FQHEResearch.ChargedB06Modular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.Basic

/-! A square minor with a certified modular echelon form is nonsingular
over the complex numbers. No reduction of the physical parameter is used. -/

namespace FQHEResearch.ChargedB06
open Matrix

private theorem cancel_F (a b : F) (ha : a ≠ 0) (h : a*b=0) : b=0 := by
  obtain ⟨i, rfl⟩ := ZMod.natCast_zmod_surjective a
  obtain ⟨j, rfl⟩ := ZMod.natCast_zmod_surjective b
  rw [← Nat.cast_mul, ZMod.natCast_zmod_eq_zero_iff_dvd] at h
  rw [Ne, ZMod.natCast_zmod_eq_zero_iff_dvd] at ha
  rw [ZMod.natCast_zmod_eq_zero_iff_dvd]
  exact ((show Nat.Prime 199 by rw [Nat.prime_def_minFac]; decide +kernel).dvd_mul.mp h).resolve_left ha

variable {m : ℕ}

theorem descend (M : Matrix (Fin m) (Fin m) F)
    (ht : ∀ i j, j < i → M i j = 0) (hd : ∀ i, M i i ≠ 0)
    (v : Fin m → F) (hv : M *ᵥ v = 0) : v = 0 := by
  funext i
  change v i = 0
  induction i using WellFounded.induction (wellFounded_gt (α := Fin m)) with
  | h i ih =>
    have he := congrFun hv i
    change (∑ j, M i j * v j) = 0 at he
    rw [Finset.sum_eq_single i] at he
    · exact cancel_F _ _ (hd i) he
    · intro j _ hn
      rcases lt_or_gt_of_ne hn with h|h
      · rw [ht i j h, zero_mul]
      · rw [ih j h, mul_zero]
    · simp

theorem minor_lift (a : Fin m → Fin m → ℕ)
    (h : ∀ v : Fin m → F, (∀ i, ∑ j, (a i j : F)*v j = 0) → v=0)
    (v : Fin m → ℂ) (hv : ∀ i, ∑ j, (a i j : ℂ)*v j = 0) : v=0 := by
  let A : Matrix (Fin m) (Fin m) ℤ := fun i j => (a i j : ℤ)
  let B := A.map (fun z => (z : F))
  let C := A.map (fun z => (z : ℂ))
  have hi : Function.Injective B.mulVec := by
    intro u w he
    apply sub_eq_zero.mp
    apply h
    have hz : B *ᵥ (u-w) = 0 := by rw [mulVec_sub, he, sub_self]
    intro i
    simpa only [B, A, mulVec, dotProduct, map_apply, Int.cast_natCast, Pi.zero_apply] using
      congrFun hz i
  have hu : IsUnit B := mulVec_surjective_iff_isUnit.mp (Finite.surjective_of_injective hi)
  letI : Fact (1 < 199) := ⟨by decide⟩
  have hd : A.det ≠ 0 := by
    intro hz
    apply ((isUnit_iff_isUnit_det _).mp hu).ne_zero
    rw [show B.det = (A.det : F) from (Int.cast_det A).symm, hz, Int.cast_zero]
  have hc : IsUnit C := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      show C.det = (A.det : ℂ) from (Int.cast_det A).symm]
    exact_mod_cast hd
  apply mulVec_injective_iff_isUnit.mpr hc
  rw [mulVec_zero]
  funext i
  simpa only [C, A, mulVec, dotProduct, map_apply, Int.cast_natCast, Pi.zero_apply] using hv i

end FQHEResearch.ChargedB06

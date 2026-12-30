import FQHEResearch.StaticD02Statistics
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! Functorial evaluation of the spinor tensors and their contact jets. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

section
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  (f : A →+* B) (hf : ∀ z : ℂ, f (algebraMap ℂ A z) = algebraMap ℂ B z)

omit [Algebra ℂ A] [Algebra ℂ B] in
theorem map_orbital (a b c d : A) (r : Label m) :
    f (orbital a b c d r) = orbital (f a) (f b) (f c) (f d) r := by
  unfold orbital
  split_ifs <;> simp only [map_mul, map_pow]

include hf

theorem map_expand (a b c d : Fin n → A) (T : Table n m) :
    f (expand m a b c d T) = expand m (f ∘ a) (f ∘ b) (f ∘ c) (f ∘ d) T := by
  change f (∑ r, T r • ∏ i, orbital (a i) (b i) (c i) (d i) (r i)) =
    ∑ r, T r • ∏ i, orbital (f (a i)) (f (b i)) (f (c i)) (f (d i)) (r i)
  simp only [map_sum, Algebra.smul_def, map_mul, hf, map_prod, map_orbital]

theorem map_delta (a b : Fin (q+1) → A) :
    f (delta a b) = delta (f ∘ a) (f ∘ b) := by
  simp only [delta, map_sum, Algebra.smul_def, map_mul, hf, map_prod, map_pow,
    Function.comp_apply]

end

open Polynomial

def point (s : Sample n) : Jet n →+* Series ℂ :=
  mapRingHom (mapRingHom (ContinuousMap.evalAlgHom ℂ ℂ s).toRingHom)

theorem point_scalar (s : Sample n) (z : ℂ) :
    point s (algebraMap ℂ (Jet n) z) = algebraMap ℂ (Series ℂ) z := by
  change point s (C (C (ContinuousMap.const _ z))) = C (C z)
  simp [point]

theorem point_coeff (s : Sample n) (P : Jet n) (a b : ℕ) :
    ((point s P).coeff a).coeff b = (P.coeff a).coeff b s := by
  simp only [point, coe_mapRingHom, coeff_map]
  rfl

def pairAt (M : ℕ) (e : Pair n) (s : Sample n) (T : Table n m) : Series ℂ :=
  point s (expand m (jetU e M) (jetV e M) (jetBarU e M) (jetBarV e M) T)

theorem pairAt_coeff (e : Pair n) (s : Sample n) (T : Table n m) (a b : ℕ) :
    ((pairAt m e s T).coeff a).coeff b = pairCoeff m e a b T s := by
  rw [pairAt, point_coeff]
  rfl

theorem pairAt_J (M : ℕ) (e : Pair (q+1)) (s : Sample (q+1)) (T : Table (q+1) m) :
    pairAt M e s (J q m T) =
    point s (delta (jetU e M) (jetV e M)) * pairAt M e s T := by
  rw [pairAt, expand_J, map_mul]
  rfl

end
end FQHEResearch.StaticD02

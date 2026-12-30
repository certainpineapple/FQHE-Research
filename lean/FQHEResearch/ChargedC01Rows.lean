import FQHEResearch.ChargedC01Flux
import FQHEResearch.ChargedC01Division
import FQHEResearch.ChargedB05Minor

/-! The free rows in (B.42) are taken in the literal first-order
row space. The two polynomial multipliers retain all their coordinates. -/

open Polynomial
namespace FQHEResearch.ChargedC01
open JainA05LocalRows JainA05RowProducts JainA02RelativeIdeal
noncomputable section

variable {r m D : ℕ}

def times (a b : ℂ[X]) : Row →ₗ[ℂ] Row where
  toFun d := leftMul a (rightMul b d)
  map_add' d e := by
    apply Prod.ext <;> simp only [JainA05RowProducts.leftMul,JainA05RowProducts.rightMul,
      Prod.fst_add,Prod.snd_add] <;> ring
  map_smul' c d := by
    apply Prod.ext <;> simp only [JainA05RowProducts.leftMul,JainA05RowProducts.rightMul,
      Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,smul_eq_C_mul] <;> ring

theorem times_injective {a b : ℂ[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.Injective (times a b) := by
  intro d e he
  have h1 : a * (d.1*b + d.2*b.derivative) = a * (e.1*b + e.2*b.derivative) :=
    congrArg Prod.fst he
  have h2 : a * (d.2*b) = a * (e.2*b) := congrArg Prod.snd he
  have h := mul_right_cancel₀ hb (mul_left_cancel₀ ha h2)
  rw [h] at h1
  exact Prod.ext (mul_right_cancel₀ hb (add_right_cancel (mul_left_cancel₀ ha h1))) h

theorem insertions_ne (p : ℕ) (t u : Args r) (a : Option (Fin r)) :
    insertions p t u a ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  split
  · exact one_ne_zero
  · exact X_sub_C_ne_zero _

abbrev Index (m : ℕ) := Fin 2 × Fin (m+2)

def embed (D m : ℕ) : (Index m → ℂ) →ₗ[ℂ] Row :=
  (chargedOriginalRowSpace m (D:ℂ)).subtype.comp
    (chargedPowerRowCoordinates m (D:ℂ) D 0 (by simp))

def basisRow (D m : ℕ) (a : Index m) := embed D m (Pi.single a 1)

theorem basisRow_mem (D m : ℕ) (a : Index m) :
    basisRow D m a ∈ chargedOriginalRowSpace m (D:ℂ) :=
  (chargedPowerRowCoordinates m (D:ℂ) D 0 (by simp) (Pi.single a 1)).prop

theorem recover (hD : 1 ≤ D) (p m : ℕ) (S : Finset ℂ) (t : Args r) :
    ∃ L : Index m → Row →ₗ[ℂ] ℂ, ∀ i j,
      L j (cleared p S t 0 none (basisRow D m i)) = if i = j then 1 else 0 := by
  have hi : Function.Injective (embed D m) :=
    Subtype.val_injective.comp (chargedPowerRowCoordinates_bijective m (D:ℂ) D 0
      (by simp) (by exact_mod_cast (show D ≠ 0 by omega))).1
  let a := chargedCenterProduct S
  let b := insertions p t 0 none
  have ht : Function.Injective (times a b) :=
    times_injective (chargedCenterProduct_ne_zero _) (insertions_ne _ _ _ _)
  obtain ⟨g,hg⟩ := ((times a b).comp (embed D m)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (ht.comp hi))
  refine ⟨fun j => (LinearMap.proj j).comp g,fun i j => ?_⟩
  have he := DFunLike.congr_fun hg (Pi.single i 1)
  change g (((times a b).comp (embed D m)) (Pi.single i 1)) = Pi.single i 1 at he
  change g (((times a b).comp (embed D m)) (Pi.single i 1)) j = _
  rw [he,Pi.single_apply]
  split_ifs <;> first | rfl | solve | contradiction | subst_vars; contradiction

end
end FQHEResearch.ChargedC01

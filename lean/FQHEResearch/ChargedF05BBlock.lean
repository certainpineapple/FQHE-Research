import FQHEResearch.ChargedF05Symbols
import FQHEResearch.JainA05Alternant

/-! Alternating expansion in the B block. No degree bound on
the polynomial carried by these rows is imposed. -/

open MvPolynomial Matrix Equiv
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA05Alternant JainA08Occupation JainA08Orbit JainA05RowPermutation JainA02PhysicalDelta

variable {n : ℕ}

def BBlock (g : Fin (n+1) → Uni) : V (n+1) :=
  (Matrix.of fun i l => chargedLiftRow l (g i)).det

theorem BBlock_X (d : Fin (n+1) →₀ ℕ) (a : ℂ) :
    exchange n 2 (monomial d a) = a • BBlock (fun i => Polynomial.X^(d i)) := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),BBlock,Matrix.det_apply',
    Finset.smul_sum,exchange_apply,← Equiv.sum_comp (Equiv.inv (Perm (Fin (n+1))))]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [character,Nat.reduceSub,pow_one,smul_eq_C_mul,map_mul,map_prod,rename_C,
    map_pow,rename_X,inv_apply,Perm.sign_inv,map_intCast,Matrix.of_apply,chargedLiftRow,
    Polynomial.eval₂_pow,Polynomial.eval₂_X]
  have h : (∏ i, (X (σ⁻¹ i) : V (n+1))^d i) = ∏ i, X i ^ d (σ i) :=
    Fintype.prod_equiv σ⁻¹ _ _ (by intro i; simp)
  rw [h]
  ring

theorem BBlock_span {S : Submodule ℂ (V (n+1))} (h : ∀ g, BBlock g ∈ S)
    (F : V (n+1)) (hF : ∀ σ : Perm (Fin (n+1)), rename σ F = F) :
    chargedVandermonde * F ∈ S := by
  have hf : Statistics 2 (chargedVandermonde * F) := by
    intro σ
    rw [charged_eq_Delta,map_mul,Delta_rename,hF]
    simp [mul_assoc]
  have hin (G : V (n+1)) : exchange n 2 G ∈ S := by
    rw [G.as_sum,map_sum]
    exact S.sum_mem fun d _ => by rw [BBlock_X]; exact S.smul_mem _ (h _)
  have he := hin (chargedVandermonde * F)
  rw [exchange_fixed _ hf] at he
  have hc : (Fintype.card (Perm (Fin (n+1))) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa only [inv_smul_smul₀ hc] using S.smul_mem (Fintype.card (Perm (Fin (n+1))) : ℂ)⁻¹ he

end FQHEResearch.OrbitalWindow.Mark

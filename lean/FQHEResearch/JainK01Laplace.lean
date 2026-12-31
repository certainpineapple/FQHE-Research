import FQHEResearch.JainK01Expansion

/-! Paper II, (A.4). Laplace expansion in ordered row coordinates.
The formula applies to an arbitrary summand of the signed sum. -/

open Equiv
namespace FQHEResearch.JainK01Laplace
open FQHEResearch.JainK01Tensor FQHEResearch.JainK01Expansion
open FQHEResearch.JainA08Orbit

variable {m : ℕ} {α : Type}

def omitAt (f : Fin (m+1) → α) (i : Fin (m+1)) := f ∘ i.succAbove

noncomputable def alternating (f : Fin m → α) (F : (Fin m → α) → ℂ) : ℂ :=
  ∑ σ : Perm (Fin m), character 2 σ * F (f ∘ σ)

theorem peel (f : Fin (m+1) → α) (F : (Fin (m+1) → α) → ℂ) :
    alternating f F =
      ∑ i : Fin (m+1), (-1 : ℂ)^i.val *
        alternating (omitAt f i) (fun g => F (Fin.cons (f i) g)) := by
  rw [alternating,Finset.univ_perm_fin_succ,← Finset.univ_product_univ,
    Finset.sum_map,Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [alternating,Finset.mul_sum]
  refine Fin.cases ?_ (fun j => ?_) i
  · refine Finset.sum_congr rfl fun σ _ => ?_
    have he : f ∘ (Perm.decomposeFin.symm (0,σ)) =
        Fin.cons (f 0) (omitAt f 0 ∘ σ) := by
      funext i
      cases i using Fin.cases <;> simp [omitAt,Perm.decomposeFin_symm_apply_succ]
    simp only [Equiv.toEmbedding_apply,he,character,Perm.decomposeFin.symm_sign]
    simp
  · rw [← Equiv.sum_comp (Equiv.mulLeft j.cycleRange)
      (fun σ => (-1 : ℂ)^j.succ.val * (character 2 σ *
        F (Fin.cons (f j.succ) (omitAt f j.succ ∘ σ))))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have he : f ∘ Perm.decomposeFin.symm (j.succ,σ) =
        Fin.cons (f j.succ) (omitAt f j.succ ∘ ⇑(j.cycleRange * σ)) := by
      funext i
      cases i using Fin.cases <;> simp [omitAt,Fin.succAbove_cycleRange,
        Perm.decomposeFin_symm_apply_succ]
    simp only [Equiv.toEmbedding_apply,show Equiv.mulLeft j.cycleRange σ =
      j.cycleRange * σ from rfl,he,character_mul]
    have hc : character 2 j.cycleRange = (-1 : ℂ)^j.val := by
      simp [character,Fin.sign_cycleRange]
    rw [hc,Fin.val_succ,pow_succ,← mul_assoc,← mul_assoc]
    simp only [character,Perm.decomposeFin.symm_sign,if_neg (Fin.succ_ne_zero j)]
    have hs : (-1 : ℂ)^j.val * (-1 : ℂ)^j.val = 1 := by
      rw [← hc,character_square]
    simp only [show 2-1=1 from rfl,pow_one,Units.val_mul,Int.cast_mul,Units.val_neg,
      Units.val_one,Int.cast_neg,Int.cast_one]
    linear_combination ((Perm.sign σ : ℤ) : ℂ) *
      F (Fin.cons (f j.succ) (omitAt f j.succ ∘ ⇑(j.cycleRange * σ))) * hs

theorem alt_sum {I : Type} [Fintype I] (f : Fin m → α)
    (g : (Fin m → α) → I → ℂ) :
    alternating f (fun z => ∑ i, g z i) = ∑ i, alternating f (fun z => g z i) := by
  simp only [alternating,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem alt_mul (f : Fin m → α) (c : ℂ) (g : (Fin m → α) → ℂ) :
    alternating f (fun z => c * g z) = c * alternating f g := by
  simp only [alternating,Finset.mul_sum,mul_left_comm c]

end FQHEResearch.JainK01Laplace

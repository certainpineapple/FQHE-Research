import FQHEResearch.ChargedF05Rank
import FQHEResearch.JainA05RankStabilityMultilinear
import FQHEResearch.JainA05PairJet

/-! W.F specialized to u=0 and v=1. These exact rows have zero
readout at both centers. Each remaining assignment has a total
derivative in one of the singleton variables with the Jacobi weight. -/

open Polynomial Function
noncomputable section
namespace FQHEResearch.OrbitalWindow
open JainA05LocalRows JainA05RankStability.Exterior JainA02RelativeIdeal
open JainA05PairJet

def quad : ℂ[X] := X^2-X

def exactRow (p j : ℕ) : Row :=
  ((quad*X^j).derivative - C (c p+1) * quad.derivative * X^j,quad*X^j)

theorem exact_pair (p j : ℕ) (w : ℂ) (hw : quad.eval w = 0) :
    left p w (exactRow p j) = 0 ∧ right w (exactRow p j) = 0 := by
  simp only [left,right,exactRow,derivative_mul,eval_sub,eval_add,eval_mul,eval_C,hw]
  constructor <;> ring

theorem ordinary_step (p j : ℕ) :
    ordinary (true,j+2) = exactRow p j + ordinary (true,j+1) +
      (2*(c p+1)) • ordinary (false,j+1) - (c p+1) • ordinary (false,j) := by
  have h : quad * X^j = X^(j+2) - X^(j+1) := by unfold quad; ring
  have h' : quad.derivative = 2*X-1 := by simp [quad,derivative_X_pow]; ring
  apply Prod.ext <;>
    simp only [ordinary,exactRow,if_true,Bool.false_eq_true,if_false,h,h',map_sub,
      Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
      smul_eq_C_mul,map_mul,map_ofNat] <;> ring

def boundary (n p : ℕ) : Submodule ℂ (P n) :=
  Submodule.span ℂ {f | ∃ r : Fin (n+1) → Row, ∃ i j,
    r i = exactRow p j ∧ f = localDet p r}

variable {p n : ℕ}

theorem update_det (b : Fin (n+1) → Label) (i : Fin (n+1)) (v : Label) :
    (detRows ((chargedVandermonde : P n)^p)).toLinearMap (ordinary ∘ b) i (ordinary v) =
    localDet p (ordinary ∘ update b i v) := by
  change detRows _ (update _ _ _) = _
  rw [detRows_apply]
  have h : update (ordinary ∘ b) i (ordinary v) = ordinary ∘ update b i v := by
    funext a
    by_cases ha : a = i
    · subst a; rw [update_self,Function.comp_apply,update_self]
    · rw [update_of_ne ha,Function.comp_apply,Function.comp_apply,update_of_ne ha]
  rw [h]
  rfl

theorem replace_derivative (p : ℕ) (b : Fin (n+1) → Label) (i : Fin (n+1))
    (j : ℕ) (hi : b i = (true,j+2))
    (h : ∀ v, ordinaryWeight v ≤ j+2 → v.2 < j+2 →
      localDet p (ordinary ∘ update b i v) ∈ boundary n p) :
    localDet p (ordinary ∘ b) ∈ boundary n p := by
  let M := (detRows ((chargedVandermonde : P n)^p)).toLinearMap (ordinary ∘ b) i
  have hm : M (exactRow p j) ∈ boundary n p := by
    change detRows _ (update _ _ _) ∈ boundary n p
    rw [detRows_apply]
    exact Submodule.subset_span ⟨_,i,j,update_self _ _ _,rfl⟩
  have hu := update_det (p:=p) b i (b i)
  rw [update_eq_self,hi,ordinary_step p j,map_sub,map_add,map_add,map_smul,map_smul,
    update_det,update_det,update_det] at hu
  rw [← hu]
  apply Submodule.sub_mem
  · apply Submodule.add_mem
    · exact Submodule.add_mem _ hm (h _ (by simp [ordinaryWeight]) (by simp))
    · exact Submodule.smul_mem _ _ (h _ (by simp [ordinaryWeight]) (by simp))
  · exact Submodule.smul_mem _ _ (h _ (by simp [ordinaryWeight]) (by simp))

end FQHEResearch.OrbitalWindow

import FQHEResearch.ChargedF05JetRows
import FQHEResearch.JainA05LocalOrders

/-! When left and right pair covectors are proportional all pair
jets vanish. The empty tail is covered by the two-body jet itself. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA05PairJet JainA05PairSweep JainA05PairSum JainA05LocalRows
open JainA05RowSweep JainA02OperatorDeterminant

variable {n p : ℕ}

def collinear (p : ℕ) (w : ℂ) (r : Fin (n+2) → Row) :=
  ∀ i j, left p w (r i)*right w (r j) = left p w (r j)*right w (r i)

theorem swap_pair (hp : 1 ≤ p) (w : ℂ) (r : Fin (n+2) → Row) (hr : collinear p w r)
    (σ : Perm (Fin (n+2))) :
    chargedPowerPairReduction p n w
      (sweepRows (chargedVandermonde^p) (r ∘ σ) -
        sweepRows (chargedVandermonde^p) ((r ∘ σ) ∘ swap 0 1)) = 0 := by
  rw [chargedVandermonde_power_two_heads p n]
  cases n with
  | succ n =>
    rw [map_sub,reduce_swap hp]
    simp only [Function.comp_apply,hr (σ 0) (σ 1),sub_self,mul_zero,zero_smul]
  | zero =>
    rw [sweepRows_apply,sweepRows_apply,show List.finRange 2 = [0,1] by decide]
    simp only [sweep,Function.comp_apply,swap_apply_left,swap_apply_right]
    rw [jet hp,hr _ _,sub_self,mul_zero,zero_smul]

theorem collinear_zero (hp : 1 ≤ p) (w : ℂ) (r : Fin (n+2) → Row)
    (hr : collinear p w r) : chargedPowerPairReduction p n w (localDet p r) = 0 := by
  let F (σ : Perm (Fin (n+2))) :=
    chargedPowerPairReduction p n w (sweepRows (chargedVandermonde^p) (r ∘ σ))
  have he : ∑ σ, signC σ • F σ = ∑ σ : Perm (Fin (n+2)), signC σ • (0 : V n) := by
    refine sum_swap (Equiv.mulRight (swap (0:Fin (n+2)) 1)) signC
      (fun σ => signC_swap σ (by simp)) F (fun _ => (0:V n)) ?_
    intro σ
    rw [sub_zero]
    have ht := swap_pair hp w r hr σ
    rw [map_sub] at ht
    exact ht
  simp only [smul_zero,Finset.sum_const_zero] at he
  rw [localDet,operatorDet,map_sum]
  simp only [signedSweep,map_smul]
  exact he

def modified (p : ℕ) (W N g : Uni) : Row :=
  (N*g - Polynomial.C (c p)*W*g.derivative,W*g)

theorem modified_collinear (p : ℕ) (W N : Uni) (w : ℂ) (g : Fin (n+2) → Uni) :
    collinear p w (modified p W N ∘ g) := by
  intro i l
  simp [left,right,modified,Polynomial.derivative_mul]
  ring

end FQHEResearch.OrbitalWindow.Mark

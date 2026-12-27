import FQHEResearch.JainA05PairSweep
import FQHEResearch.ChargedB01PowerExpansion

/-! Paper I, §10. Head contraction of a signed sum of row
assignments. The same lemma can be applied to a second pair. -/

open MvPolynomial Equiv
namespace FQHEResearch.JainA05PairSum
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02OperatorDeterminant
open FQHEResearch.JainA05LocalRows
open FQHEResearch.JainA05RowSweep
open FQHEResearch.JainA05PairJet
open FQHEResearch.JainA05PairSweep

variable {I : Type*} [Fintype I] {q p : ℕ}

theorem sum_swap {V : Type*} [AddCommGroup V] [Module ℂ V] (e : Perm I)
    (a : I → ℂ) (ha : ∀ i, a (e i) = -a i) (F G : I → V)
    (h : ∀ i, F i - F (e i) = G i - G (e i)) :
    ∑ i, a i • F i = ∑ i, a i • G i := by
  have he (X : I → V) :
      ∑ i, a i • (X i - X (e i)) = (2:ℂ) • ∑ i, a i • X i := by
    simp only [smul_sub,Finset.sum_sub_distrib]
    have hh : (∑ i, a i • X (e i)) = -∑ i, a i • X i := by
      conv_rhs => rw [← Equiv.sum_comp e]
      simp only [ha,neg_smul,Finset.sum_neg_distrib,neg_neg]
    rw [hh,sub_neg_eq_add,two_smul]
  apply smul_right_injective _ (show (2:ℂ) ≠ 0 by norm_num)
  dsimp only
  rw [← he F,← he G]
  simp only [h]

theorem contract (hp : 1 ≤ p) (w : ℂ) (H : P (q+2))
    (e : Perm I) (a : I → ℂ) (r : I → Fin (q+3) → Row)
    (ha : ∀ i, a (e i) = -a i) (hr : ∀ i, r (e i) = r i ∘ swap 0 1) :
    chargedPowerPairReduction p (q+1) w
        (∑ i, a i • sweepRows ((chargedDifference 0 1)^p*H) (r i)) =
      chargedPowerPairScalar p 1 • ∑ i,
        (a i * left p w (r i 0) * right w (r i 1)) •
          sweepRows (chargedPairSpecialize (q+1) w H) (tail (r i)) := by
  rw [map_sum]
  simp only [map_smul]
  let G (i : I) := (chargedPowerPairScalar p 1 * (left p w (r i 0)*right w (r i 1))) •
    sweepRows (chargedPairSpecialize (q+1) w H) (tail (r i))
  refine (sum_swap e a ha _ G ?_).trans ?_
  · intro i
    rw [hr,reduce_swap hp]
    simp only [G,hr,swap_tail,Function.comp_apply,swap_apply_left,swap_apply_right,
      mul_sub,sub_smul]
  · rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [G,smul_smul]
    congr 1
    ring

noncomputable def signC {n : ℕ} (σ : Perm (Fin n)) : ℂ := ((Perm.sign σ : ℤ):ℂ)

theorem signC_swap {n : ℕ} (σ : Perm (Fin n)) {i j : Fin n} (h : i ≠ j) :
    signC (σ * swap i j) = -signC σ := by
  simp [signC,Perm.sign_swap h]

noncomputable def weight (p : ℕ) (w : ℂ) (R : Fin (q+3) → Row)
    (σ : Perm (Fin (q+3))) : ℂ :=
  signC σ * left p w (R (σ 0)) * right w (R (σ 1))

theorem first_pair (hp : 1 ≤ p) (w : ℂ) (R : Fin (q+3) → Row) :
    chargedPowerPairReduction p (q+1) w (localDet p R) =
      chargedPowerPairScalar p 1 • ∑ σ : Perm (Fin (q+3)), weight p w R σ •
        sweepRows (chargedPairSpecialize (q+1) w (chargedPowerPairSpectator p (q+1)))
          (tail (R ∘ σ)) := by
  rw [localDet,chargedVandermonde_power_two_heads]
  apply contract hp w _ (Equiv.mulRight (swap (0:Fin (q+3)) 1)) signC (fun σ => R ∘ σ)
  · intro σ
    exact signC_swap σ (by simp)
  · intro σ
    rfl

end FQHEResearch.JainA05PairSum

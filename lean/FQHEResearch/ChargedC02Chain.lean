import FQHEResearch.ChargedC02Two
import FQHEResearch.ChargedB02AllPairColumnOrder

/-! A vanishing electronic state forces all two-point tests to
vanish. Pair contraction commutes with moving the two B columns
to the front, with no sign. -/

namespace FQHEResearch.ChargedC02
noncomputable section

variable {a p n : ℕ} {κ t u : ℂ}

def two (f g : Label a → ℂ) (T : Tensor a (n+2)) : Tensor a n :=
  chargedContract g (chargedContract f T)

theorem two_alt (f g : Label a → ℂ) {T : Tensor a (n+2)} (ha : chargedTensorAlt T) :
    chargedTensorAlt (two f g T) :=
  chargedTensorAlt_contract _ (chargedTensorAlt_contract _ ha _) _

theorem two_comm (T : Tensor a (n+3)) (ha : chargedTensorAlt T) (f g r : Label a → ℂ) :
    two f g (chargedContract r T) = chargedContract r (two f g T) := by
  rw [two,two,chargedContract_anticommute T (chargedTensorAlt_to_head _ ha) f r,
    chargedContract_anticommute (chargedContract f T)
      (chargedTensorAlt_to_head _ (chargedTensorAlt_contract T ha f)) r g]
  funext x
  simp only [chargedContract,mul_neg,Finset.sum_neg_distrib]

theorem two_swap (T : Tensor a (n+4)) (ha : chargedTensorAlt T) (f g l r : Label a → ℂ) :
    two f g (two l r T) = two l r (two f g T) := by
  change two f g (chargedContract r (chargedContract l T)) = _
  rw [two_comm _ (chargedTensorAlt_contract T ha l),two_comm T ha]
  rfl

def dead (p : ℕ) (κ : ℂ) (S : Finset ℂ) (T : Tensor a (n+1)) : Prop :=
  chargedPowerProjection κ (chargedPowerC p) T
    (chargedPowerWCross p (chargedCenterProduct S) * chargedVandermonde ^ p) = 0

theorem dead_step (hp : 1 ≤ p) (hκ : κ ≠ 0) (S : Finset ℂ) {w : ℂ} (hw : w ∉ S)
    (T : Tensor a (n+3)) (ha : chargedTensorAlt T) (h : dead p κ S T) :
    dead p κ (insert w S) (two (chargedEvalCovector 0 w) (chargedEvalCovector 1 w) T) := by
  letI : NoZeroDivisors (MvPolynomial (Fin (n+1)) ℂ) := finiteMvPolynomial_noZeroDivisors ℂ _
  unfold dead at h
  have he := congrArg (chargedPowerPairReduction p (n+1) w) h
  rw [chargedPowerPair_center_step p hp κ S w hw T ha,map_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (MvPolynomial.C_ne_zero.mpr
    (mul_ne_zero (chargedPowerPairScalar_ne p hp κ hκ)
      (pow_ne_zero _ (chargedCenterProduct_eval_ne_zero_off S w hw))))

abbrev width (k : ℕ) := chargedB02RemainingCount 0 k

theorem all_pairs (hp : 1 ≤ p) (hκ : κ ≠ 0) (k : ℕ) (S : Finset ℂ)
    (ha : a = 2*(S.card+k)+1) (z : Fin k → ℂ) (hz : Function.Injective z)
    (hS : ∀ i, z i ∉ S) (ht : t ∉ S) (hu : u ∉ S)
    (hzt : ∀ i, z i ≠ t) (hzu : ∀ i, z i ≠ u)
    (T : Tensor a (width k+2)) (halt : chargedTensorAlt T)
    (hker : ∀ w ∈ S, ∀ b : Fin 2, chargedContract (chargedEvalCovector b w) T = 0)
    (hzero : dead p κ S T)
    (hj : chargedB02AllPairChain k z (two (bCov t) (bJet t) T) = 0)
    (hj' : chargedB02AllPairChain k z (two (bCov u) (bJet u) T) = 0) :
    chargedB02AllPairChain k z (two (bCov t) (bCov u) T) = 0 := by
  classical
  induction k generalizing S with
  | zero =>
    exact residual_zero hp hκ ha T halt hker hzero ht hu hj hj'
  | succ k ih =>
    let l := chargedEvalCovector (a:=a) 0 (z 0)
    let r := chargedEvalCovector (a:=a) 1 (z 0)
    have hS' : ∀ i, Fin.tail z i ∉ insert (z 0) S := by
      intro i hi
      rcases Finset.mem_insert.mp hi with h | h
      · exact Fin.succ_ne_zero i (hz h)
      · exact hS i.succ h
    have hc : a = 2*((insert (z 0) S).card+k)+1 := by
      rw [Finset.card_insert_of_not_mem (hS 0)]
      omega
    obtain ⟨ha',hk⟩ := chargedNext_center_common_kernel S (z 0) T halt hker
    change chargedB02AllPairChain k (Fin.tail z) (two l r (two (bCov t) (bCov u) T)) = 0
    rw [← two_swap T halt]
    refine ih (insert (z 0) S) hc (Fin.tail z) (fun i j h => Fin.succ_inj.mp (hz h))
      hS' (by simp [ht,(hzt 0).symm]) (by simp [hu,(hzu 0).symm])
      (fun i => hzt i.succ) (fun i => hzu i.succ) (two l r T) ha' hk
      (dead_step hp hκ S (hS 0) T halt hzero) ?_ ?_
    · rw [two_swap T halt]
      exact hj
    · rw [two_swap T halt]
      exact hj'

end
end FQHEResearch.ChargedC02

import FQHEResearch.ChargedB02GridRecovery
import FQHEResearch.ChargedB02QHOriginalPlusD

namespace FQHEResearch
open scoped BigOperators

/-- All pairs, d=1, in the original p=2 coordinates. -/
noncomputable def chargedB02QHAllDecoder (κ : ℂ) (h : ℕ) :
    MvPolynomial (Fin (chargedB02RemainingCount 0 h)) ℂ→ₗ[ℂ](chargedB02HighIndex h (h+2)→ℂ) :=
  chargedB02GridRecover (h+2)
    (fun z=>(chargedB02Eval (Fin.elim0 : Fin 0→ℂ)).comp (chargedB02AllPairReadoutLinear h z))
    (fun z=>chargedB02PairScalar κ h ∅ z*(Matrix.vandermonde z).det)

theorem chargedB02QHAllDecoder_apply (κ : ℂ) (hκ : κ≠0) (h : ℕ) (hh : 0<h)
    (F : chargedB02HighIndex h (h+2)→ℂ) :
    chargedB02QHAllDecoder κ h (chargedB02QHAllLinear κ h F)=F := by
  apply chargedB02GridRecover_eq
  intro t ht
  have hz := (chargedB02Nodes_injective (h+2)).comp ht
  exact ⟨mul_ne_zero (chargedB02PairScalar_ne_zero κ hκ h ∅ _ hz (by simp))
    (Matrix.det_vandermonde_ne_zero_iff.mpr hz),
    chargedB02QHProjection_readout_all κ h hh _ hz F⟩

/-- The n+1 residual singletons are evaluated at fixed extra centers.
When h=0 there are no pairs and this samples the filled first level. -/
noncomputable def chargedB02QHPlusDecoder (κ : ℂ) (n h : ℕ) :
    MvPolynomial (Fin (chargedB02RemainingCount n h+1)) ℂ→ₗ[ℂ]
      (chargedB02HighIndex h (n+h+3)→ℂ) :=
  let Z := chargedB02Extra (n+h+3) (n+1)
  chargedB02GridRecover (n+h+3)
    (fun z=>(chargedB02Eval Z).comp (chargedB02PairReadoutLinear n h z))
    (fun z=>chargedB02QHNumericFactor κ n h z Z)

theorem chargedB02QHPlusDecoder_apply (κ : ℂ) (hκ : κ≠0) (n h : ℕ)
    (F : chargedB02HighIndex h (n+h+3)→ℂ) :
    chargedB02QHPlusDecoder κ n h (chargedB02QHNonemptyLinear κ n h F)=F := by
  unfold chargedB02QHPlusDecoder
  dsimp only
  apply chargedB02GridRecover_eq
  intro t ht
  have hz := (chargedB02Nodes_injective (n+h+3)).comp ht
  exact ⟨chargedB02QHNumericFactor_nonzero κ hκ n h _ _ hz
    (chargedB02Extra_injective _ _) (fun i j=>chargedB02Nodes_ne_extra _ _ (t i) j),
    chargedB02QHProjection_readout_nonempty κ n h _ hz _ F⟩

theorem chargedB02_QH_recovery (n d : ℕ) (hn : 0<n) (hd : 1≤d) (hnd : d≤n+1) :
    let κ := chargedB02PhysicalKappa n d
    (d=1 → Function.LeftInverse (chargedB02QHAllDecoder κ n) (chargedB02QHAllLinear κ n)) ∧
    (2≤d → Function.LeftInverse (chargedB02QHPlusDecoder κ (2*d-3) (n+1-d))
      (chargedB02QHNonemptyLinear κ (2*d-3) (n+1-d))) := by
  have hk := chargedB02PhysicalKappa_ne_zero n d hn hd hnd
  exact ⟨fun _=>chargedB02QHAllDecoder_apply _ hk n hn,fun _=>chargedB02QHPlusDecoder_apply _ hk _ _⟩

end FQHEResearch

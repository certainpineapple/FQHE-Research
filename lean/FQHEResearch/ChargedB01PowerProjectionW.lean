import FQHEResearch.ChargedB01PowerWFactorRows
import FQHEResearch.ChargedProjectionWFactor

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedPowerBasisLinear {a q : ℕ} (κ c : ℂ) (i : Fin (q+1))
    (r : Fin 2 × Fin a) : MvPolynomial (Fin (q+1)) ℂ→ₗ[ℂ]MvPolynomial (Fin (q+1)) ℂ where
  toFun := chargedRowAt i (chargedPowerBasisA κ c r) (chargedPowerBasisB r)
  map_add' H K := chargedRowAt_add i _ _ H K
  map_smul' z H := by
    simp only [Algebra.smul_def,RingHom.id_apply,MvPolynomial.algebraMap_eq]
    exact chargedRowAt_mul_independent i _ _ _ _ (chargedPartial_C i z)

noncomputable def chargedPowerWRowLinear {d q : ℕ} (κ c : ℂ) (W : ℂ[X])
    (i : Fin (q+1)) (r : Fin 2 × Fin d) :
    MvPolynomial (Fin (q+1)) ℂ→ₗ[ℂ]MvPolynomial (Fin (q+1)) ℂ where
  toFun := chargedPowerRowFG κ c i (W*chargedBasisF r) (W*chargedBasisG r)
  map_add' H K := chargedRowAt_add i _ _ H K
  map_smul' z H := by
    simp only [Algebra.smul_def,RingHom.id_apply,MvPolynomial.algebraMap_eq]
    unfold chargedPowerRowFG
    exact chargedRowAt_mul_independent i _ _ _ _ (chargedPartial_C i z)

theorem chargedPowerMixRows_basis {a d q : ℕ} (κ c : ℂ) (W : ℂ[X]) (ha : W.natDegree+d≤a) :
    chargedMixRows (chargedBlockMatrix (chargedMultiplyMatrix W : Fin a→Fin d→ℂ))
      (fun i : Fin (q+1)=>chargedPowerBasisLinear κ c i)=
      fun i=>chargedPowerWRowLinear κ c W i := by
  classical
  funext i v
  apply LinearMap.ext
  intro H
  change (∑ r : Fin 2 × Fin a, (chargedBlockMatrix (chargedMultiplyMatrix W) r v •
    chargedPowerBasisLinear κ c i r)) H=_
  simp only [LinearMap.sum_apply,LinearMap.smul_apply]
  simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq]
  exact chargedPowerW_mix_row κ c W ha i v H

theorem chargedPowerListLinearApply_basis {a q : ℕ} (κ c : ℂ)
    (r : Fin (q+1)→Fin 2 × Fin a) (l : List (Fin (q+1))) (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedListLinearApply (fun i=>chargedPowerBasisLinear κ c i (r i)) l H =
      chargedQPSecondRowsApply (chargedPowerBasisA κ c) chargedPowerBasisB (fun _=>0) r l H := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [chargedListLinearApply,chargedQPSecondRowsApply,chargedSecondRowAt_zero_C,ih]
    rfl

theorem chargedPowerListLinearApply_W {d q : ℕ} (κ c : ℂ) (W : ℂ[X])
    (r : Fin (q+1)→Fin 2 × Fin d) (l : List (Fin (q+1))) (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedListLinearApply (fun i=>chargedPowerWRowLinear κ c W i (r i)) l H =
      chargedPowerWRowsApply κ c W r l H := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [chargedListLinearApply,chargedPowerWRowsApply,ih]; rfl

/-- Complete actual tensor quotient bridge. Every coordinate
multiply-by-W matrix is the row mixture, hence all row tensors
including superpositions are transported, not just simple wedges. -/
theorem chargedPowerProjection_W_factor {a d q : ℕ} (p : ℕ) (hp : 1≤p) (κ c : ℂ) (W : ℂ[X])
    (ha : W.natDegree+d≤a)
    (Q : (Fin (q+1)→Fin 2 × Fin d)→ℂ) (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPowerProjection κ c
      (chargedTensorTransform (chargedBlockMatrix (chargedMultiplyMatrix W : Fin a→Fin d→ℂ))
        (q+1) Q) (chargedPowerWCross p W*H) =
      chargedPowerWCross p W*∑ r : Fin (q+1)→Fin 2 × Fin d,
        (MvPolynomial.C (Q r)*chargedPowerClearedRowsApply κ c W (C (2*(p:ℂ)-c)*W.derivative)
          r (List.finRange (q+1)) H) := by
  classical
  let M := chargedBlockMatrix (chargedMultiplyMatrix W : Fin a→Fin d→ℂ)
  let L := fun i : Fin (q+1)=>chargedPowerBasisLinear (a:=a) κ c i
  unfold chargedPowerProjection chargedQPProjectOnList
  change (∑ u : Fin (q+1)→Fin 2 × Fin a,
    (MvPolynomial.C (chargedTensorTransform M (q+1) Q u)*
      chargedQPSecondRowsApply (chargedPowerBasisA κ c) chargedPowerBasisB (fun _=>0)
        u (List.finRange (q+1)) (chargedPowerWCross p W*H)))=_
  have he (u : Fin (q+1)→Fin 2 × Fin a) :
      chargedQPSecondRowsApply (chargedPowerBasisA κ c) chargedPowerBasisB (fun _=>0)
        u (List.finRange (q+1)) (chargedPowerWCross p W*H)=
        chargedOrderedLinear (q+1) L u (chargedPowerWCross p W*H) := by
    rw [chargedOrderedLinear_finRange,chargedPowerListLinearApply_basis]
  simp only [he]
  have hmix := chargedTensorTransform_ordered_sum M (q+1) L Q (chargedPowerWCross p W*H)
  simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq] at hmix
  rw [hmix]
  have hm : chargedMixRows M L=fun i : Fin (q+1)=>chargedPowerWRowLinear κ c W i :=
    chargedPowerMixRows_basis κ c W ha
  rw [hm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [chargedOrderedLinear_finRange,chargedPowerListLinearApply_W,chargedPowerWRowsApply_cross p hp]
  ring

end FQHEResearch

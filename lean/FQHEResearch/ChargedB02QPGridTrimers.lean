import FQHEResearch.ChargedB02QPGridPairs
import FQHEResearch.ChargedB02QPOriginalBranches

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- Boundary case n=3d. All h+1 groups are trimers. -/
noncomputable def chargedB02QPAllDecoder (h a : ℕ) (P : ℂ) :
    MvPolynomial (Fin (2+3*h+1)) ℂ→ₗ[ℂ](chargedB02HighIndex (1+h) a→ℂ) :=
  let trim := fun Z : Fin (1+h)→ℂ=>fun i : Fin (h+1)=>Z (Fin.cast (by omega : h+1=1+h) i)
  chargedB02GridRecover a
    (fun Z=>(chargedB02Eval (Fin.elim0 : Fin 0→ℂ)).comp (chargedQPAllTrimerReadout h (trim Z)))
    (fun Z=>chargedQPAllTrimerScalar h (trim Z) 1*
      (((h+1:ℕ):ℂ)*(9/11)-P)*(Matrix.vandermonde Z).det^2)

theorem chargedB02QPAllDecoder_apply (h a : ℕ) (P : ℂ)
    (hP : ((h+1:ℕ):ℂ)*(9/11)≠P)
    (Ahi Bhi : Fin a→ℂ[X]) (F : chargedB02HighIndex (1+h) a→ℂ) :
    chargedB02QPAllDecoder h a P (chargedQPAllTrimerProjectionLinear h a P Ahi Bhi F)=F := by
  classical
  unfold chargedB02QPAllDecoder
  dsimp only
  apply chargedB02GridRecover_eq
  intro t ht
  let Z := chargedB02Nodes a ∘ t
  have hZ : Function.Injective Z := (chargedB02Nodes_injective a).comp ht
  let z : Fin (h+1)→ℂ := fun i=>Z (Fin.cast (by omega : h+1=1+h) i)
  have hz : Function.Injective z := by
    intro i j hh
    have e := congrArg (fun i : Fin (1+h)=>i.val) (hZ hh)
    exact Fin.ext e
  let w := chargedQPGroupCenters 1 h (fun i=>z i.castSucc) (fun _=>z (Fin.last h))
  have hwZ : w=Z := by
    funext i
    dsimp only [w]
    rw [chargedQPGroupCenters_last]
    dsimp only [z]
    congr 1
  have hw : Function.Injective w := by rw [hwZ]; exact hZ
  let β := chargedQPGroupWeights 1 h (fun _=>(9/11:ℝ))
  let b := chargedQPWeightAt w β
  have hb (j : Fin (1+h)) : b (w j)=β j := chargedQPWeightAt_eval w β hw j
  have hsum : (∑ x∈Finset.univ.image w,(b x:ℂ))=((h+1:ℕ):ℂ)*(9/11) := by
    rw [chargedQPWeightAt_sum w β hw]
    dsimp only [β]
    rw [chargedQPGroupWeights_sum_complex]
    simp only [Complex.ofReal_div,Complex.ofReal_ofNat,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,Nat.cast_one]
    ring
  have hprod : chargedQPAllTrimerScalar h z 1*(Matrix.vandermonde w).det^2≠0 := by
    dsimp only [w]
    rw [chargedQPAllTrimerScalar_cross]
    apply mul_ne_zero (pow_ne_zero _ (by norm_num))
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    by_cases hh : i<j
    · rw [if_pos hh]
      exact pow_ne_zero _ (sub_ne_zero.mpr (fun he=>hh.ne (hz he.symm)))
    · simp [hh]
  constructor
  · rw [hwZ] at hprod
    rw [mul_right_comm]
    exact mul_ne_zero hprod (sub_ne_zero.mpr hP)
  · have he := chargedQPAllTrimerProjection_readout h a P Ahi Bhi F z hw b hb
    dsimp only [w] at hsum hwZ
    rw [hsum,hwZ] at he
    change MvPolynomial.eval (Fin.elim0 : Fin 0→ℂ)
      (chargedQPAllTrimerReadout h z (chargedQPAllTrimerProjection h a P Ahi Bhi F))=
      chargedQPAllTrimerScalar h z 1*(((h+1:ℕ):ℂ)*(9/11)-P)*
        (Matrix.vandermonde Z).det^2*MvPolynomial.eval Z (chargedB02HighCombination F)
    rw [he,MvPolynomial.eval_C]

/-- Finite coefficient inversion at the actual removed flux. Both
decoder matrices are independent of the lower A and B lifts of the
occupied third-shell C monomials. -/
theorem chargedB02_QP_recovery (n d : ℕ) (hd : 1≤d) (hn : 3*d≤n)
    (Ahi Bhi : Fin (n+3-d)→ℂ[X]) :
    let P := chargedQPOriginalP n
    (n=3*d → Function.LeftInverse (chargedB02QPAllDecoder (2*d-1) (n+3-d) P)
      (chargedQPAllTrimerProjectionLinear (2*d-1) (n+3-d) P Ahi Bhi)) ∧
    (3*d<n → Function.LeftInverse (chargedB02QPMixedDecoder (n-3*d-1) (2*d) (n+3-d) P)
      (chargedQPTrimerPairProjectionLinear (n-3*d-1) (2*d) (n+3-d) P Ahi Bhi)) := by
  dsimp only
  have hp := chargedQPOriginal_weight_ne n d hd hn
  constructor
  · intro he
    have hP : ((2*d-1+1:ℕ):ℂ)*(9/11)≠chargedQPOriginalP n := by
      rw [show 2*d-1+1=2*d by omega]
      simpa only [show n-3*d=0 by omega,Nat.cast_zero,zero_mul,add_zero] using hp
    exact chargedB02QPAllDecoder_apply _ _ _ hP Ahi Bhi
  · intro he
    have hP : ((2*d:ℕ):ℂ)*(9/11)+((n-3*d-1+1:ℕ):ℂ)*(1/2)≠chargedQPOriginalP n := by
      rwa [show n-3*d-1+1=n-3*d by omega]
    exact chargedB02QPMixedDecoder_apply _ _ _ _ hP Ahi Bhi

end FQHEResearch

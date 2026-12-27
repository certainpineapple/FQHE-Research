import FQHEResearch.ChargedB02QPPairInjectivity

namespace FQHEResearch
open Polynomial Matrix
open scoped BigOperators

/-- Actual high occupation projection in the entirely-trimer branch. -/
noncomputable def chargedQPAllTrimerProjection (h a : ℕ) (P : ℂ)
    (Ahi Bhi : Fin a→ℂ[X]) (f : chargedB02HighIndex (1+h) a→ℂ) :
    MvPolynomial (Fin (2+3*h+1)) ℂ :=
  ∑ S,MvPolynomial.C (f S)*
    chargedQPProjectOnList (chargedQPLabelA (1+h) a P Ahi)
      (chargedQPLabelB (1+h) a Bhi) (chargedQPLabelC (1+h) a)
      (chargedQPWedgeTensor (chargedQPOccupiedMatrix
        (chargedQPGroupOccupiedLabels 2 1 1 chargedQPTrimerBaseEquiv h a
          (chargedB02HighTuple S))))
      (chargedQPTrimerList 2 h) (chargedVandermonde^2)

noncomputable def chargedQPAllTrimerProjectionLinear (h a : ℕ) (P : ℂ)
    (Ahi Bhi : Fin a→ℂ[X]) :
    (chargedB02HighIndex (1+h) a→ℂ)→ₗ[ℂ]MvPolynomial (Fin (2+3*h+1)) ℂ where
  toFun:=chargedQPAllTrimerProjection h a P Ahi Bhi
  map_add' f g := by
    classical
    simp only [chargedQPAllTrimerProjection,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' c f := by
    classical
    simp only [chargedQPAllTrimerProjection,Pi.smul_apply,smul_eq_mul,map_mul,RingHom.id_apply,
      Algebra.smul_def,MvPolynomial.algebraMap_eq,Finset.mul_sum,mul_assoc]

/-- Exact full physical all-trimer readout, arbitrary high coefficients. -/
theorem chargedQPAllTrimerProjection_readout
    (h a : ℕ) (P : ℂ) (Ahi Bhi : Fin a→ℂ[X])
    (f : chargedB02HighIndex (1+h) a→ℂ) (z : Fin (h+1)→ℂ)
    (hz : Function.Injective (chargedQPGroupCenters 1 h (fun i=>z i.castSucc) (fun _=>z (Fin.last h))))
    (b : ℂ→ℝ)
    (hb : ∀ j,b (chargedQPGroupCenters 1 h (fun i=>z i.castSucc) (fun _=>z (Fin.last h)) j)=
      chargedQPGroupWeights 1 h (fun _=>(9/11:ℝ)) j) :
    chargedQPAllTrimerReadout h z (chargedQPAllTrimerProjection h a P Ahi Bhi f)=
      MvPolynomial.C (chargedQPAllTrimerScalar h z 1*
        ((∑ w∈Finset.univ.image (chargedQPGroupCenters 1 h (fun i=>z i.castSucc) (fun _=>z (Fin.last h))),(b w:ℂ))-P)*
        (Matrix.vandermonde (chargedQPGroupCenters 1 h (fun i=>z i.castSucc) (fun _=>z (Fin.last h)))).det^2*
        MvPolynomial.eval (chargedQPGroupCenters 1 h (fun i=>z i.castSucc) (fun _=>z (Fin.last h)))
          (chargedB02HighCombination f)) := by
  classical
  let Z := chargedQPGroupCenters 1 h (fun i=>z i.castSucc) (fun _=>z (Fin.last h))
  let D := chargedQPAllTrimerScalar h z 1*
      ((∑ w∈Finset.univ.image Z,(b w:ℂ))-P)*(Matrix.vandermonde Z).det^2
  change chargedQPAllTrimerReadout h z (chargedQPAllTrimerProjection h a P Ahi Bhi f)=
    MvPolynomial.C (D*MvPolynomial.eval Z (chargedB02HighCombination f))
  unfold chargedQPAllTrimerProjection
  simp only [map_sum,chargedQPAllTrimerReadout_Cmul]
  simp_rw [chargedQPAllTrimer_occupied_readout h a P Ahi Bhi z _ hz b hb]
  simp only [chargedB02HighCombination,map_sum,map_mul,MvPolynomial.eval_C,
    chargedB02HighPoly_eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  dsimp only [D,Z]
  simp only [←map_mul]
  congr 1 <;> ring

/-- Original entirely-trimer physical projection injectivity, no
spectator or leftover pair. Distinct centers selected by actual
high-polynomial coefficient recovery. -/
theorem chargedQPAllTrimerReadout_detects (h a : ℕ) (P : ℂ)
    (Ahi Bhi : Fin a→ℂ[X]) (hP : ((h+1:ℕ):ℂ)*(9/11)≠P)
    (F : chargedB02HighIndex (1+h) a→ℂ)
    (hzero : ∀ z : Fin (h+1)→ℂ,
      chargedQPAllTrimerReadout h z (chargedQPAllTrimerProjection h a P Ahi Bhi F)=0) : F=0 := by
  classical
  by_contra hF
  obtain ⟨Z,hZ,hval⟩ := chargedB02HighCombination_distinct F hF
  let z : Fin (h+1)→ℂ := fun i=>Z (Fin.cast (by omega : h+1=1+h) i)
  have hz : Function.Injective z := by
    intro i j hh
    apply Fin.ext
    have he := congrArg (fun k : Fin (1+h)=>k.val) (hZ hh)
    exact he
  let w := chargedQPGroupCenters 1 h (fun i=>z i.castSucc) (fun _=>z (Fin.last h))
  have hwZ : w=Z := by
    funext i
    dsimp only [w]
    rw [chargedQPGroupCenters_last]
    dsimp only [z]
    congr 1 <;> apply Fin.ext <;> rfl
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
  have hPb : (∑ x∈Finset.univ.image w,(b x:ℂ))-P≠0 := by
    apply sub_ne_zero.mpr
    rw [hsum]
    exact hP
  have hprod : chargedQPAllTrimerScalar h z 1*(Matrix.vandermonde w).det^2≠0 := by
    dsimp only [w]
    rw [chargedQPAllTrimerScalar_cross]
    apply mul_ne_zero (pow_ne_zero _ (by norm_num))
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    by_cases hh : i<j
    · rw [if_pos hh]
      exact pow_ne_zero _ (sub_ne_zero.mpr (fun he=>hh.ne (hz he.symm)))
    · simp [hh]
  let D := chargedQPAllTrimerScalar h z 1*
      ((∑ x∈Finset.univ.image w,(b x:ℂ))-P)*(Matrix.vandermonde w).det^2
  have hD : D≠0 := by
    intro hd
    apply mul_ne_zero hprod hPb
    calc
      _ = D := by dsimp only [D]; ring
      _ = 0 := hd
  have he := chargedQPAllTrimerProjection_readout h a P Ahi Bhi F z hw b hb
  rw [hzero z] at he
  change (0 : MvPolynomial (Fin 0) ℂ)=MvPolynomial.C
    (D*MvPolynomial.eval w (chargedB02HighCombination F)) at he
  rw [hwZ] at he
  exact (MvPolynomial.C_ne_zero.mpr (mul_ne_zero hD hval)) he.symm


theorem chargedQPAllTrimerProjection_injective (h a : ℕ) (P : ℂ)
    (Ahi Bhi : Fin a→ℂ[X]) (hP : ((h+1:ℕ):ℂ)*(9/11)≠P) :
    Function.Injective (chargedQPAllTrimerProjectionLinear h a P Ahi Bhi) := by
  intro f g he
  apply sub_eq_zero.mp
  apply chargedQPAllTrimerReadout_detects h a P Ahi Bhi hP (f-g)
  intro z
  have hz : chargedQPAllTrimerProjectionLinear h a P Ahi Bhi (f-g)=0 := by
    rw [map_sub,he,sub_self]
  change chargedQPAllTrimerProjection h a P Ahi Bhi (f-g)=0 at hz
  rw [hz,map_zero]

theorem chargedQPAllTrimerProjection_finrank (h a : ℕ) (P : ℂ)
    (Ahi Bhi : Fin a→ℂ[X]) (hP : ((h+1:ℕ):ℂ)*(9/11)≠P) :
    Module.finrank ℂ (LinearMap.range (chargedQPAllTrimerProjectionLinear h a P Ahi Bhi))=
      Nat.choose a (1+h) := by
  rw [←(LinearEquiv.ofInjective _ (chargedQPAllTrimerProjection_injective h a P Ahi Bhi hP)).finrank_eq,
    Module.finrank_pi_fintype]
  simp [chargedB02HighIndex_card]

end FQHEResearch

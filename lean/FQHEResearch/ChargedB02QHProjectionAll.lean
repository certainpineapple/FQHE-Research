import FQHEResearch.ChargedB02AllPairColumnOrder
import FQHEResearch.ChargedB02QHProjectionNonempty

namespace FQHEResearch
open Matrix
open scoped BigOperators

noncomputable def chargedB02AllOccupantMatrix (h : ℕ) (r : Fin h→Fin (h+2)) :
    Matrix (Fin (chargedB02RemainingCount 0 h)) (Fin 2 × Fin (h+1)) ℂ :=
  fun i t=>match chargedB02AllColumnCode h i with
    | Sum.inl j=>chargedB02LowRow j t
    | Sum.inr k=>chargedB02HighRow (r k) t

theorem chargedB02AllOccupant_det (h : ℕ) (z : Fin h→ℂ) (r : Fin h→Fin (h+2)) :
    chargedB02AllPairChain h z (chargedWedgeTensor (chargedB02AllOccupantMatrix h r)) =
      (Matrix.vandermonde z).det*(Matrix.of (fun (i j : Fin h)=>(z j)^(r i).val)).det := by
  classical
  let e := chargedB02AllColumnEquiv h
  let F := chargedB02AllInterleave (a:=h+1) h z
  let M := chargedB02AllOccupantMatrix h r * Matrix.of (fun (t : Fin 2 × Fin (h+1)) (j : Fin (chargedB02RemainingCount 0 h))=>F j t)
  let L := (Matrix.vandermonde z).transpose
  let B : Matrix (Fin h) (Fin h) ℂ := fun i j=>(z j)^(r i).val
  let C : Matrix (Fin h) (Fin h) ℂ := fun i j=>∑ t,chargedB02HighRow (r i) t*chargedEvalCovector 0 (z j) t
  have hr (i : Fin h ⊕ Fin h) : chargedB02AllColumnCode h (e.symm i)=i := e.apply_symm_apply i
  have hl (j : Fin h) : F (e.symm (Sum.inl j))=chargedEvalCovector 0 (z j) :=
    chargedB02AllColumn_left h z j
  have hb (j : Fin h) : F (e.symm (Sum.inr j))=chargedB02BasisB (z j) :=
    chargedB02AllColumn_right h z j
  have he : M.submatrix e.symm e.symm=Matrix.fromBlocks L 0 C B := by
    ext i j
    change (∑ t,chargedB02AllOccupantMatrix h r (e.symm i) t*F (e.symm j) t)=_
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [chargedB02AllOccupantMatrix,hr,hl,Matrix.fromBlocks_apply₁₁,L,
          Matrix.transpose_apply,Matrix.vandermonde_apply]
        exact chargedB02LowRow_F i (z j)
      | inr j =>
        simp only [chargedB02AllOccupantMatrix,hr,hb,Matrix.fromBlocks_apply₁₂,Matrix.zero_apply]
        exact chargedB02LowRow_B i (z j)
    | inr i =>
      cases j with
      | inl j =>
        simp only [chargedB02AllOccupantMatrix,hr,hl,Matrix.fromBlocks_apply₂₁,C]
      | inr j =>
        simp only [chargedB02AllOccupantMatrix,hr,hb,Matrix.fromBlocks_apply₂₂,B]
        exact chargedB02HighRow_B (r i) (z j)
  rw [chargedB02AllPairChain_covector_eval h z _ (chargedWedgeTensor_alt _),
    chargedB02CovectorEval_wedge]
  change M.det=_
  calc
    _ = (M.submatrix e.symm e.symm).det := (Matrix.det_submatrix_equiv_self e.symm M).symm
    _ = L.det*B.det := by rw [he,Matrix.det_fromBlocks_zero₁₂]
    _ = _ := by
      dsimp only [L]
      rw [Matrix.det_transpose]
      have hB : B = Matrix.of (fun (i j : Fin h)=>z j^(r i).val) := by ext i j; rfl
      rw [hB]

theorem chargedB02AllPairReadout_add (h : ℕ) (z : Fin h→ℂ)
    (P Q : MvPolynomial (Fin (chargedB02RemainingCount 0 h)) ℂ) :
    chargedB02AllPairReadout h z (P+Q)=chargedB02AllPairReadout h z P+chargedB02AllPairReadout h z Q := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [chargedB02AllPairReadout,map_add,ih]

noncomputable def chargedB02AllPairReadoutLinear (h : ℕ) (z : Fin h→ℂ) :
    MvPolynomial (Fin (chargedB02RemainingCount 0 h)) ℂ→ₗ[ℂ]MvPolynomial (Fin 0) ℂ where
  toFun:=chargedB02AllPairReadout h z
  map_add' := chargedB02AllPairReadout_add h z
  map_smul' c P := by
    simpa only [Algebra.smul_def,RingHom.id_apply,MvPolynomial.algebraMap_eq] using
      chargedB02AllPairReadout_C_mul h z c P

noncomputable def chargedB02QHProjection_all (κ : ℂ) (h : ℕ)
    (f : chargedB02HighIndex h (h+2)→ℂ) :
    MvPolynomial (Fin (chargedB02RemainingCount 0 h)) ℂ :=
  ∑ S,MvPolynomial.C (f S)*
    chargedProjectionLinear κ
      (chargedWedgeTensor (chargedB02AllOccupantMatrix h (chargedB02HighTuple S)))
      ((chargedVandermonde : MvPolynomial (Fin (chargedB02RemainingCount 0 h)) ℂ)^2)

theorem chargedB02AllOccupant_readout (κ : ℂ) (h : ℕ) (hh : 0<h)
    (z : Fin h→ℂ) (hz : Function.Injective z) (r : Fin h→Fin (h+2)) :
    chargedB02AllPairReadout h z (chargedProjectionLinear κ
      (chargedWedgeTensor (chargedB02AllOccupantMatrix h r))
      ((chargedVandermonde : MvPolynomial (Fin (chargedB02RemainingCount 0 h)) ℂ)^2)) =
    MvPolynomial.C (chargedB02PairScalar κ h ∅ z*(Matrix.vandermonde z).det*
      (Matrix.of (fun (i j : Fin h)=>(z j)^(r i).val)).det) := by
  cases h with
  | zero => omega
  | succ h =>
    have he := chargedB02AllPairReadout_physical κ h ∅ z hz (by simp) _ (chargedWedgeTensor_alt (chargedB02AllOccupantMatrix (h+1) r))
    rw [chargedB02EmptyWCross,one_mul,chargedB02AllOccupant_det] at he
    simpa [mul_assoc] using he

theorem chargedB02QHProjection_readout_all (κ : ℂ) (h : ℕ) (hh : 0<h)
    (z : Fin h→ℂ) (hz : Function.Injective z) (f : chargedB02HighIndex h (h+2)→ℂ) :
    MvPolynomial.eval (Fin.elim0 : Fin 0→ℂ)
      (chargedB02AllPairReadout h z (chargedB02QHProjection_all κ h f)) =
      chargedB02PairScalar κ h ∅ z*(Matrix.vandermonde z).det*
        MvPolynomial.eval z (chargedB02HighCombination f) := by
  classical
  change MvPolynomial.eval (Fin.elim0 : Fin 0→ℂ)
    (chargedB02AllPairReadoutLinear h z (chargedB02QHProjection_all κ h f))=_
  rw [chargedB02QHProjection_all,map_sum]
  have he (c : ℂ) (P : MvPolynomial (Fin (chargedB02RemainingCount 0 h)) ℂ) :
      chargedB02AllPairReadoutLinear h z (MvPolynomial.C c*P)=
        MvPolynomial.C c*chargedB02AllPairReadout h z P := chargedB02AllPairReadout_C_mul h z c P
  simp only [map_sum,he,map_mul,MvPolynomial.eval_C]
  simp_rw [chargedB02AllOccupant_readout κ h hh z hz]
  simp only [MvPolynomial.eval_C,chargedB02HighCombination,map_sum,map_mul,chargedB02HighPoly_eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  ring

/-- Original +1 flux lowest CF branch for arbitrary n>0: projection of
the entire lowest shell plus selected high monomial rows is injective. -/
theorem chargedB02QHProjection_injective_all (κ : ℂ) (hκ : κ≠0) (h : ℕ) (hh : 0<h) :
    Function.Injective (chargedB02QHProjection_all κ h) := by
  classical
  intro f g he
  by_contra hne
  have hfg : f-g≠0 := fun hz=>hne (sub_eq_zero.mp hz)
  obtain ⟨z,hz,hv⟩ := chargedB02HighCombination_distinct (f-g) hfg
  have hfac := mul_ne_zero (chargedB02PairScalar_ne_zero κ hκ h ∅ z hz (by simp))
    (chargedB02Vandermonde_numeric_nonzero z hz)
  have hvf := congrArg (fun P=>MvPolynomial.eval (Fin.elim0 : Fin 0→ℂ)
    (chargedB02AllPairReadout h z P)) he
  dsimp only at hvf
  rw [chargedB02QHProjection_readout_all κ h hh z hz f,
    chargedB02QHProjection_readout_all κ h hh z hz g] at hvf
  have he' := mul_left_cancel₀ hfac hvf
  apply hv
  have hs : chargedB02HighCombination (f-g)=chargedB02HighCombination f-chargedB02HighCombination g := by
    simp only [chargedB02HighCombination,Pi.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib]
  rw [hs,map_sub,he',sub_self]

end FQHEResearch

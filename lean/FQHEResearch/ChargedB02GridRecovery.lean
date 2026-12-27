import FQHEResearch.ChargedB02Grid
import FQHEResearch.ChargedB02DistinctCenterNonzero

namespace FQHEResearch
open Matrix
open scoped BigOperators

variable {b c : ℕ}

theorem chargedB02GridCoeff_occupation (x : Fin c→ℂ) (hx : Function.Injective x)
    (U S : chargedB02HighIndex b c) :
    chargedB02GridCoeff x (chargedB02HighTuple U)
      (fun t=>MvPolynomial.eval (x ∘ t) (chargedB02HighPoly (chargedB02HighTuple S))) =
      if S=U then 1 else 0 := by
  classical
  simp_rw [chargedB02HighPoly_eval]
  rw [←chargedB02HighPoly_coeff_subset S U,chargedB02HighPoly_expansion,
    MvPolynomial.coeff_sum]
  change chargedB02GridCoeff x (chargedB02HighTuple U)
    (fun t=>(Matrix.of (fun i j : Fin b=>x (t j)^(chargedB02HighTuple S i).val)).det)=_
  rw [chargedB02GridCoeff_alternant x hx]
  apply Finset.sum_congr rfl
  intro π _
  rw [MvPolynomial.coeff_monomial]
  by_cases he : chargedB02HighTuple U=chargedB02HighTuple S ∘ π
  · have hv : chargedExponentVector (fun i=>(chargedB02HighTuple U i).val)=
        chargedExponentVector (fun i=>(chargedB02HighTuple S (π i)).val) := by rw [he]; rfl
    simp [he,hv,Function.comp_def]
  · have hv : chargedExponentVector (fun i=>(chargedB02HighTuple U i).val)≠
        chargedExponentVector (fun i=>(chargedB02HighTuple S (π i)).val) := by
      intro h
      apply he
      funext i
      exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)
    simp [he,hv,Ne.symm hv]

theorem chargedB02GridCoeff_combination (x : Fin c→ℂ) (hx : Function.Injective x)
    (U : chargedB02HighIndex b c) (f : chargedB02HighIndex b c→ℂ) :
    chargedB02GridCoeff x (chargedB02HighTuple U)
      (fun t=>MvPolynomial.eval (x ∘ t) (chargedB02HighCombination f)) = f U := by
  classical
  have h :
      (fun t : Fin b→Fin c=>MvPolynomial.eval (x ∘ t) (chargedB02HighCombination f)) =
        ∑ S,f S • (fun t : Fin b→Fin c=>
          MvPolynomial.eval (x ∘ t) (chargedB02HighPoly (chargedB02HighTuple S))) := by
    funext t
    simp only [chargedB02HighCombination,map_sum,map_mul,MvPolynomial.eval_C,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [h,map_sum]
  simp only [map_smul,smul_eq_mul,chargedB02GridCoeff_occupation x hx]
  simp

theorem chargedB02HighCombination_repeated (f : chargedB02HighIndex b c→ℂ)
    (z : Fin b→ℂ) (hz : ¬ Function.Injective z) :
    MvPolynomial.eval z (chargedB02HighCombination f)=0 := by
  classical
  unfold Function.Injective at hz
  push_neg at hz
  obtain ⟨i,j,hij,hne⟩ := hz
  rw [chargedB02HighCombination,map_sum]
  apply Finset.sum_eq_zero
  intro S _
  rw [map_mul,chargedB02HighPoly_eval]
  apply mul_eq_zero_of_right
  apply Matrix.det_zero_of_column_eq hne
  intro k
  simp only [Matrix.of_apply,hij]

/-- The first c nonnegative integers label the high-shell sampling grid.
Extra fixed centers, when needed, can be chosen consecutively from c. -/
def chargedB02Nodes (c : ℕ) (j : Fin c) : ℂ := j.val

def chargedB02Extra (c n : ℕ) (j : Fin n) : ℂ := ((c+j.val:ℕ):ℂ)

theorem chargedB02Nodes_injective (c : ℕ) : Function.Injective (chargedB02Nodes c) := by
  intro i j h
  unfold chargedB02Nodes at h
  exact Fin.ext (Nat.cast_injective h)

theorem chargedB02Extra_injective (c n : ℕ) : Function.Injective (chargedB02Extra c n) := by
  intro i j h
  unfold chargedB02Extra at h
  exact Fin.ext (Nat.add_left_cancel (Nat.cast_injective h))

theorem chargedB02Nodes_ne_extra (c n : ℕ) (i : Fin c) (j : Fin n) :
    chargedB02Nodes c i≠chargedB02Extra c n j := by
  intro h
  have he : i.val=c+j.val := Nat.cast_injective (R:=ℂ) h
  omega

variable {E : Type*} [AddCommMonoid E] [Module ℂ E]

/-- Interpolation directly from electron readouts. Outside the branch
this is still a linear map. Repeated centers are skipped, so their
vanishing normalization is never needed in the reconstruction. -/
noncomputable def chargedB02GridRecover (c : ℕ) (L : (Fin b→ℂ)→E→ₗ[ℂ]ℂ)
    (D : (Fin b→ℂ)→ℂ) : E→ₗ[ℂ](chargedB02HighIndex b c→ℂ) := by
  classical
  let M : E→ₗ[ℂ]((Fin b→Fin c)→ℂ) := LinearMap.pi fun t=>
    if Function.Injective t then
      (D (chargedB02Nodes c ∘ t))⁻¹ • L (chargedB02Nodes c ∘ t) else 0
  exact LinearMap.pi fun U=>
    (chargedB02GridCoeff (chargedB02Nodes c) (chargedB02HighTuple U)).comp M

theorem chargedB02GridRecover_eq (L : (Fin b→ℂ)→E→ₗ[ℂ]ℂ)
    (D : (Fin b→ℂ)→ℂ) (P : E) (f : chargedB02HighIndex b c→ℂ)
    (h : ∀ t : Fin b→Fin c,Function.Injective t→
      let z := chargedB02Nodes c ∘ t
      D z≠0 ∧ L z P=D z*MvPolynomial.eval z (chargedB02HighCombination f)) :
    chargedB02GridRecover c L D P=f := by
  classical
  funext U
  refine Eq.trans ?_
    (chargedB02GridCoeff_combination _ (chargedB02Nodes_injective c) U f)
  simp only [chargedB02GridRecover,LinearMap.pi_apply,LinearMap.comp_apply]
  congr 1
  funext t
  rw [LinearMap.pi_apply]
  by_cases ht : Function.Injective t
  · obtain ⟨hne,he⟩ := h t ht
    rw [if_pos ht,LinearMap.smul_apply,smul_eq_mul,he,inv_mul_cancel_left₀ hne]
  · have hn : ¬ Function.Injective (chargedB02Nodes c ∘ t) := by
      intro hh
      exact ht (hh.of_comp)
    rw [if_neg ht,LinearMap.zero_apply,chargedB02HighCombination_repeated f _ hn]

/-- Scalar-valued evaluation on the remaining coordinates after a
sequence of linear collision maps. -/
noncomputable def chargedB02Eval (z : Fin b→ℂ) : MvPolynomial (Fin b) ℂ→ₗ[ℂ]ℂ where
  toFun := MvPolynomial.eval z
  map_add' := map_add _
  map_smul' a P := by
    simp only [MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C,
      RingHom.id_apply,smul_eq_mul]

end FQHEResearch

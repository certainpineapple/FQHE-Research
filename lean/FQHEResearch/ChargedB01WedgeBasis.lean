import FQHEResearch.ChargedB01PhysicalMap
import FQHEResearch.ChargedPhysicalDeterminant
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Perm.Sign

namespace FQHEResearch
open scoped BigOperators

abbrev chargedWedgeIndex (a s : ℕ) :=
  {S : Finset (Fin 2 × Fin a) // S∈(Finset.univ : Finset (Fin 2 × Fin a)).powersetCard s}

theorem chargedWedgeIndex_card (a s : ℕ) :
    Fintype.card (chargedWedgeIndex a s)=Nat.choose (2*a) s := by
  classical
  simp [chargedWedgeIndex,Finset.card_powersetCard,Fintype.card_prod]

noncomputable def chargedWedgeEnum {a s : ℕ} (S : chargedWedgeIndex a s) :
    Fin s ≃ ↥S.val :=
  Fintype.equivOfCardEq (by
    have h := (Finset.mem_powersetCard.mp S.property).2
    simpa using h.symm)

noncomputable def chargedWedgeTuple {a s : ℕ} (S : chargedWedgeIndex a s) :
    Fin s→Fin 2 × Fin a := fun i=>(chargedWedgeEnum S i).val

theorem chargedWedgeTuple_injective {a s : ℕ} (S : chargedWedgeIndex a s) :
    Function.Injective (chargedWedgeTuple S) := by
  intro i j h
  apply (chargedWedgeEnum S).injective
  exact Subtype.ext h

theorem chargedWedgeTuple_mem {a s : ℕ} (S : chargedWedgeIndex a s) (i : Fin s) :
    chargedWedgeTuple S i∈S.val := (chargedWedgeEnum S i).property

noncomputable def chargedWedgeBasisTensor {a s : ℕ} (S : chargedWedgeIndex a s) :
    chargedAlternatingTensorSpace a s :=
  ⟨chargedWedgeTensor (fun i u=>if chargedWedgeTuple S i=u then 1 else 0),
    chargedWedgeTensor_alt _⟩

theorem chargedWedgeBasisTensor_eval {a s : ℕ} (S U : chargedWedgeIndex a s) :
    (chargedWedgeBasisTensor S).val (chargedWedgeTuple U)=if S=U then 1 else 0 := by
  classical
  by_cases h : S=U
  · subst U
    rw [if_pos rfl]
    change (Matrix.submatrix (fun i u=>if chargedWedgeTuple S i=u then (1:ℂ) else 0)
      id (chargedWedgeTuple S)).det=1
    have he : Matrix.submatrix (fun i u=>if chargedWedgeTuple S i=u then (1:ℂ) else 0)
        id (chargedWedgeTuple S) = (1 : Matrix (Fin s) (Fin s) ℂ) := by
      ext i j
      simp [Matrix.one_apply,Matrix.submatrix_apply,(chargedWedgeTuple_injective S).eq_iff]
    rw [he,Matrix.det_one]
  · rw [if_neg h]
    have hNS : ¬U.val⊆S.val := by
      intro hsub
      apply h
      apply Subtype.ext
      have hs := (Finset.mem_powersetCard.mp S.property).2
      have hu := (Finset.mem_powersetCard.mp U.property).2
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hs,hu])).symm
    obtain ⟨u,hu,hnot⟩ := Finset.not_subset.mp hNS
    let j := (chargedWedgeEnum U).symm ⟨u,hu⟩
    have hj : chargedWedgeTuple U j=u := congrArg Subtype.val ((chargedWedgeEnum U).apply_symm_apply ⟨u,hu⟩)
    change (Matrix.submatrix (fun i v=>if chargedWedgeTuple S i=v then (1:ℂ) else 0)
      id (chargedWedgeTuple U)).det=0
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    have hh : chargedWedgeTuple S i≠u := fun e=>hnot (e ▸ chargedWedgeTuple_mem S i)
    simp [Matrix.submatrix_apply,hj,hh]

noncomputable def chargedWedgeRestrict (a s : ℕ) :
    chargedAlternatingTensorSpace a s→ₗ[ℂ](chargedWedgeIndex a s→ℂ) where
  toFun T S := T.val (chargedWedgeTuple S)
  map_add' T U := rfl
  map_smul' c T := rfl

theorem chargedWedgeRestrict_surjective (a s : ℕ) :
    Function.Surjective (chargedWedgeRestrict a s) := by
  classical
  intro f
  refine ⟨∑ S,f S • chargedWedgeBasisTensor S,?_⟩
  funext U
  simp only [map_sum,map_smul,RingHom.id_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    chargedWedgeRestrict,LinearMap.coe_mk,AddHom.coe_mk,chargedWedgeBasisTensor_eval]
  rw [Finset.sum_eq_single U]
  · simp
  · intro S hS hne
    simp [hne]
  · simp

end FQHEResearch

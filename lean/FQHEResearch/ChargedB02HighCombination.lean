import FQHEResearch.ChargedB02QHRecovery
import FQHEResearch.ChargedVandermondeExpansion
import Mathlib.Data.Finset.Powerset

namespace FQHEResearch
open Matrix Equiv Equiv.Perm
open scoped BigOperators

abbrev chargedB02HighIndex (b c : ℕ) :=
  {S : Finset (Fin c) // S∈(Finset.univ : Finset (Fin c)).powersetCard b}

noncomputable def chargedB02HighTuple {b c : ℕ} (S : chargedB02HighIndex b c) :
    Fin b→Fin c :=
  let e : Fin b≃↥S.val := Fintype.equivOfCardEq (by
    have hc := (Finset.mem_powersetCard.mp S.property).2
    simpa using hc.symm)
  fun i=>(e i).val

theorem chargedB02HighTuple_injective {b c : ℕ} (S : chargedB02HighIndex b c) :
    Function.Injective (chargedB02HighTuple S) := by
  intro i j h
  unfold chargedB02HighTuple at h
  exact (Fintype.equivOfCardEq _).injective (Subtype.ext h)

theorem chargedB02HighTuple_image {b c : ℕ} (S : chargedB02HighIndex b c) :
    Finset.univ.image (chargedB02HighTuple S)=S.val := by
  classical
  ext j
  unfold chargedB02HighTuple
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ((Fintype.equivOfCardEq _ : Fin b≃↥S.val) i).property
  · intro hj
    let e : Fin b≃↥S.val := Fintype.equivOfCardEq (by
      have hc := (Finset.mem_powersetCard.mp S.property).2
      simpa using hc.symm)
    exact ⟨e.symm ⟨j,hj⟩,congrArg Subtype.val (e.apply_symm_apply ⟨j,hj⟩)⟩

noncomputable def chargedB02HighPoly {b c : ℕ} (r : Fin b→Fin c) :
    MvPolynomial (Fin b) ℂ :=
  (Matrix.of (fun (i j : Fin b)=>(MvPolynomial.X j : MvPolynomial (Fin b) ℂ)^(r i).val)).det

theorem chargedB02HighPoly_expansion {b c : ℕ} (r : Fin b→Fin c) :
    chargedB02HighPoly r =
      ∑ π : Equiv.Perm (Fin b),
        MvPolynomial.monomial (chargedExponentVector (fun i=>(r (π i)).val))
          ((Equiv.Perm.sign π : ℤ):ℂ) := by
  classical
  rw [chargedB02HighPoly,Matrix.det_apply]
  simp only [Matrix.of_apply,Units.smul_def,zsmul_eq_mul,←chargedExponentMonomial,map_intCast]

theorem chargedB02HighPoly_coeff_subset {b c : ℕ} (S U : chargedB02HighIndex b c) :
    MvPolynomial.coeff (chargedExponentVector (fun i=>(chargedB02HighTuple U i).val))
      (chargedB02HighPoly (chargedB02HighTuple S))=if S=U then 1 else 0 := by
  classical
  rw [chargedB02HighPoly_expansion]
  simp only [MvPolynomial.coeff_sum]
  by_cases hSU : S=U
  · subst U
    rw [if_pos rfl,Finset.sum_eq_single (1 : Equiv.Perm (Fin b))]
    · simp
    · intro π hπ hne
      have he : chargedExponentVector (fun i=>(chargedB02HighTuple S (π i)).val)≠
          chargedExponentVector (fun i=>(chargedB02HighTuple S i).val) := by
        intro h
        apply hne
        apply Equiv.ext; intro i
        apply chargedB02HighTuple_injective S
        apply Fin.ext
        exact congrFun (Finsupp.equivFunOnFinite.symm.injective h) i
      simp [MvPolynomial.coeff_monomial,he,Ne.symm he]
    · simp
  · rw [if_neg hSU]
    apply Finset.sum_eq_zero
    intro π hπ
    have hn : chargedExponentVector (fun i=>(chargedB02HighTuple S (π i)).val)≠
        chargedExponentVector (fun i=>(chargedB02HighTuple U i).val) := by
      intro h
      have he (i : Fin b) : chargedB02HighTuple S (π i)=chargedB02HighTuple U i := by
        apply Fin.ext
        exact congrFun (Finsupp.equivFunOnFinite.symm.injective h) i
      apply hSU
      apply Subtype.ext
      rw [←chargedB02HighTuple_image S,←chargedB02HighTuple_image U]
      ext j
      simp only [Finset.mem_image,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨π.symm i,by rw [←he,π.apply_symm_apply]⟩
      · rintro ⟨i,rfl⟩
        exact ⟨π i,he i⟩
    simp [MvPolynomial.coeff_monomial,hn,Ne.symm hn]

noncomputable def chargedB02HighCombination {b c : ℕ} (f : chargedB02HighIndex b c→ℂ) :
    MvPolynomial (Fin b) ℂ :=
  ∑ S,MvPolynomial.C (f S)*chargedB02HighPoly (chargedB02HighTuple S)

theorem chargedB02HighCombination_coeff {b c : ℕ} (f : chargedB02HighIndex b c→ℂ)
    (U : chargedB02HighIndex b c) :
    MvPolynomial.coeff (chargedExponentVector (fun i=>(chargedB02HighTuple U i).val))
      (chargedB02HighCombination f)=f U := by
  classical
  simp only [chargedB02HighCombination,MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,
    chargedB02HighPoly_coeff_subset]
  rw [Finset.sum_eq_single U]
  · simp
  · intro S hS hne
    simp [hne]
  · simp

theorem chargedB02HighCombination_injective {b c : ℕ} :
    Function.Injective (chargedB02HighCombination (b:=b) (c:=c)) := by
  intro f g h
  funext S
  rw [←chargedB02HighCombination_coeff f S,h,chargedB02HighCombination_coeff g S]

end FQHEResearch

import FQHEResearch.JainA02GroupShift
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02SupportSymmetry
open FQHEResearch.JainA02GroupShift
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- Linear coefficient functional selecting exact support and
total degree. This prevents treating coefficient extraction as
a multiplicative ring map. -/
noncomputable def weightLinear (r : ℕ) (T : Finset I) :
    MvPolynomial I R →ₗ[R] R :=
  Finsupp.linearCombination R (fun d : I→₀ℕ=>
    if d.support=T ∧ total d=r then 1 else 0)

theorem weightLinear_monomial (r : ℕ) (T : Finset I) (d : I→₀ℕ) (c : R) :
    weightLinear r T (MvPolynomial.monomial d c)=
      if d.support=T ∧ total d=r then c else 0 := by
  classical
  change Finsupp.linearCombination R _ (Finsupp.single d c)=_
  simp only [Finsupp.linearCombination_single,smul_eq_mul]
  split_ifs <;> simp

theorem weightLinear_eq (P : MvPolynomial I R) (r : ℕ) (T : Finset I) :
    weightLinear r T P=supportWeight P r T := by
  classical
  have h : P=∑ d∈P.support,MvPolynomial.monomial d (MvPolynomial.coeff d P) := MvPolynomial.as_sum P
  nth_rewrite 1 [h]
  simp only [map_sum,weightLinear_monomial,supportWeight]

/-- Relabeling exponent variables by a bijection preserves
total degree and maps the exact exponent support. -/
theorem total_mapDomain (σ : Equiv.Perm I) (d : I→₀ℕ) :
    total (Finsupp.mapDomain σ d)=total d := by
  unfold total
  rw [← σ.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  exact Finsupp.mapDomain_apply σ.injective d i
  all_goals simp

theorem support_mapDomain (σ : Equiv.Perm I) (d : I→₀ℕ) :
    (Finsupp.mapDomain σ d).support=d.support.map σ.toEmbedding := by
  rw [Finsupp.mapDomain_support_of_injective σ.injective]
  ext i; simp
  constructor
  · rintro ⟨a,ha,he⟩
    have h' : a=σ.symm i := σ.injective (he.trans (σ.apply_symm_apply i).symm)
    simpa [h'] using ha
  · intro hi
    exact ⟨σ.symm i,hi,σ.apply_symm_apply i⟩

/-- Symmetry of the actual shifted polynomial implies exact
support coefficient covariance under every particle permutation. -/
theorem weight_rename (P : MvPolynomial I R) (σ : Equiv.Perm I)
    (r : ℕ) (T : Finset I) :
    supportWeight (MvPolynomial.rename σ P) r (T.map σ.toEmbedding)=supportWeight P r T := by
  classical
  rw [← weightLinear_eq,← weightLinear_eq]
  have h : P=∑ d∈P.support,MvPolynomial.monomial d (MvPolynomial.coeff d P) := MvPolynomial.as_sum P
  rw [h]
  simp only [map_sum,MvPolynomial.rename_monomial,weightLinear_monomial,total_mapDomain,support_mapDomain]
  apply Finset.sum_congr rfl
  intro d _
  have he : d.support.map σ.toEmbedding=T.map σ.toEmbedding ↔ d.support=T :=
    ⟨fun h => Finset.map_injective σ.toEmbedding h,fun h=>congrArg (Finset.map σ.toEmbedding) h⟩
  simp [he]

/-- Any two equally sized subsets are related by a permutation
of the whole finite physical block, using equivalences on both
subsets and their complements. -/
theorem perm_same_card (S T : Finset I) (h : S.card=T.card) :
    ∃ σ : Equiv.Perm I,S.map σ.toEmbedding=T := by
  classical
  let e := Finset.equivOfCardEq h
  have hc : (Sᶜ).card=(Tᶜ).card := by simp [Finset.card_compl,h]
  let f := Finset.equivOfCardEq hc
  let p : {i : I // i∈S} ⊕ {i : I // i∉S} ≃ I := Equiv.sumCompl (fun i=>i∈S)
  let q : {i : I // i∈T} ⊕ {i : I // i∉T} ≃ I := Equiv.sumCompl (fun i=>i∈T)
  let f' : {i : I // i∉S} ≃ {i : I // i∉T} :=
    (Equiv.subtypeEquivRight (fun i=>by simp)).trans
      (f.trans (Equiv.subtypeEquivRight (fun i=>by simp)))
  let σ := p.symm.trans ((Equiv.sumCongr e f').trans q)
  have hmap (i : {i : I // i∈S}) : σ i.val=(e i).val := by
    simp [σ,p,q,Equiv.sumCompl_apply_symm_of_pos,i.prop]
  refine ⟨σ,?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,hji⟩ := Finset.mem_map.mp hi
    have he := hmap ⟨j,hj⟩
    change σ j=i at hji
    rw [← hji,he]
    exact (e ⟨j,hj⟩).prop
  · intro hi
    let j := e.symm ⟨i,hi⟩
    refine Finset.mem_map.mpr ⟨j.val,j.prop,?_⟩
    change σ j.val=i
    rw [hmap,e.apply_symm_apply]

/-- Cardinal-only support weights, rigorously derived from
actual particle-permutation symmetry. -/
theorem symmetric_weight_same_card (P : MvPolynomial I R)
    (hP : ∀ σ : Equiv.Perm I,MvPolynomial.rename σ P=P)
    (r : ℕ) (S T : Finset I) (h : S.card=T.card) :
    supportWeight P r S=supportWeight P r T := by
  obtain ⟨σ,hσ⟩ := perm_same_card S T h
  have he := weight_rename P σ r S
  rw [hP σ,hσ] at he
  exact he.symm

end FQHEResearch.JainA02SupportSymmetry

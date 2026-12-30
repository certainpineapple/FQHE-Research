import FQHEResearch.JainA09Slater
import FQHEResearch.JainA09Multiplicity
import FQHEResearch.JainA09Exchange

/-! Paper I, §28. Reading one coefficient per occupied subset
identifies the physical fermion weight space with a function space. -/

open MvPolynomial
namespace FQHEResearch.JainA09SlaterRank
open FQHEResearch Module
open JainA09Slater JainA09Subsets JainA09Exchange JainA09Multiplicity
open JainA08Occupation JainA08Orbit JainA02PhysicalHilbert JainA02FluxBasis
open JainA05RankStability.Exterior JainA09Coefficients JainA01OriginalLocalBinding

variable {n M t : ℕ}

theorem orbit_diag (s : Slater n M t) : coeff (powers s) (orbit 2 (powers s)) = 1 := by
  rw [orbit,coeff_sum,Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp [character]
  · intro σ _ h
    have hn : Finsupp.mapDomain σ (powers s) ≠ powers s := by
      intro he
      apply h
      apply Equiv.ext
      intro i
      apply powers_inj s
      have hh := DFunLike.congr_fun he (σ i)
      rw [Finsupp.mapDomain_apply σ.injective] at hh
      exact hh.symm
    simp [coeff_smul,rename_monomial,coeff_monomial,hn,Ne.symm hn]
  · simp

theorem orbit_off (s u : Slater n M t) (h : s ≠ u) :
    coeff (powers u) (orbit 2 (powers s)) = 0 := by
  by_contra hn
  have he := (orbit_support s hn).1
  rw [levels_powers] at he
  exact h (Subtype.ext he.symm)

noncomputable abbrev Fermions (n M t : ℕ) := weight Finset.univ (sector n 2 M) t

noncomputable def read (n M t : ℕ) : Fermions n M t →ₗ[ℂ] (Slater (n+1) M t → ℂ) :=
  LinearMap.pi fun s => ((lcoeff ℂ (powers s)).comp
    (polynomial n M)).comp (Fermions n M t).subtype

theorem read_injective : Function.Injective (read n M t) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  have hm := x.prop
  apply Subtype.ext
  change x.val = 0
  obtain ⟨f,hf⟩ := (physicalEquiv n M).surjective x.val
  rw [← hf,weight_mem,sector_stats,JainA06.weight_grade] at hm
  have hn : f = 0 := by
    apply Subtype.ext
    ext d
    rw [Submodule.coe_zero,coeff_zero]
    by_contra hd
    have hi := fermion_injective (by decide) (by decide) hm.1 hd
    have hs : levels d ∈ states (M+1) (n+1) t := by
      rw [states_iff,levels,Finset.card_image_of_injective _ hi,Finset.card_univ,
        Fintype.card_fin,Finset.sum_image hi.injOn,← degree_eq_sum]
      refine ⟨?_,rfl,(congrFun Finsupp.degree_eq_weight_one d).trans (hm.2 hd)⟩
      intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((monomial_le_degreeOf i (mem_support_iff.mpr hd)).trans (f.prop i)))
    let s : Slater (n+1) M t := ⟨_,hs⟩
    obtain ⟨σ,hσ⟩ := powers_perm s d hi rfl
    have he : coeff (powers s) (polynomial n M x.val) = 0 := congrFun hx s
    rw [← hf,polynomial_apply] at he
    have hc := coeff_rename_exact σ f.val d
    rw [hσ,(statistics_iff _ _).mp hm.1 σ,coeff_smul,he,smul_zero] at hc
    exact hd hc.symm
  rw [← hf,hn,(physicalEquiv n M).map_zero]

theorem read_surjective : Function.Surjective (read n M t) := by
  classical
  let make := fun s : Slater (n+1) M t => (⟨orbit 2 (powers s),orbit_flux s⟩ : FluxSpace n M)
  have hm (s) : physicalEquiv _ _ (make s) ∈ Fermions n M t := by
    rw [Fermions,weight_mem,sector_stats,JainA06.weight_grade]
    exact ⟨orbit_statistics _ _,orbit_grade s⟩
  intro v
  refine ⟨∑ s, v s • (⟨_,hm s⟩ : Fermions n M t),?_⟩
  funext u
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply]
  rw [Finset.sum_eq_single u]
  · change v u • coeff (powers u) (polynomial n M (physicalEquiv _ _ (make u))) = _
    rw [polynomial_apply,smul_eq_mul]
    exact (congrArg (v u * ·) (orbit_diag u)).trans (mul_one _)
  · intro s _ hs
    change v s • coeff (powers u) (polynomial n M (physicalEquiv _ _ (make s))) = _
    rw [polynomial_apply]
    exact (congrArg (v s • ·) (orbit_off s u hs)).trans (smul_zero _)
  · simp

theorem weight_count (n M t : ℕ) :
    finrank ℂ (Fermions n M t) = count (M+1) (n+1) t := by
  rw [(LinearEquiv.ofBijective (read n M t) ⟨read_injective,read_surjective⟩).finrank_eq,
    Module.finrank_pi,Fintype.card_coe,state_count]

end FQHEResearch.JainA09SlaterRank

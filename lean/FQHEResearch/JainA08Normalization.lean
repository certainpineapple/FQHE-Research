import FQHEResearch.JainA08RootValue

/-! Paper I, §24. Rank and fibers of the actual root coefficient. -/

open MvPolynomial
namespace FQHEResearch.JainA08Normalization
open FQHEResearch.JainA08RootLabel
open FQHEResearch.JainA08RootValue
open FQHEResearch.JainA08Singlets
open FQHEResearch.JainA08Original
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02FourBoundary
open FQHEResearch.JainA08Reverse

variable {M n : ℕ}

noncomputable def rootFunctional (h : M+1 = 2*n) (p : ℕ) :
    squeezedSinglets h p →ₗ[ℂ] ℂ :=
  (lcoeff ℂ (rootLabel h p)).comp (squeezedSinglets h p).subtype

theorem exists_monic (p : ℕ) (h : M+1 = 2*n) (hn : 2 ≤ n) (hp : 1 ≤ p) :
    ∃ f : squeezedSinglets h p, rootFunctional h p f = 1 := by
  rcases hn.eq_or_lt with he | hlt
  · subst n
    have hm : M = 3 := by omega
    subst M
    let f : squeezedSinglets h p := ⟨nativeFour p,four_le_squeezed p hp (nativeFour_mem p hp)⟩
    have hc : rootFunctional h p f ≠ 0 := nativeFour_root p hp
    refine ⟨(rootFunctional h p f)⁻¹ • f,?_⟩
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hc]
  · obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
    have hm : M = N k := by have := count_eq k; omega
    subst M
    exact ⟨projected k p 0 hp,projected_root k p 0 hp⟩

/-- Fixing [z^ρ]f = 1 cuts out a translate of a (d−1)-dimensional
linear space. The translate is nonempty for all shells, even N = 4. -/
theorem original_root_normalization (p : ℕ) (h : M+1 = 2*n) (hn : 2 ≤ n) (hp : 1 ≤ p) :
    Module.finrank ℂ (LinearMap.ker (rootFunctional h p)) = (M+1+2)/4 - 1 ∧
    ∃ f : squeezedSinglets h p, rootFunctional h p f = 1 ∧
      ∀ g : squeezedSinglets h p, rootFunctional h p g = 1 ↔
        g - f ∈ LinearMap.ker (rootFunctional h p) := by
  obtain ⟨f,hf⟩ := exists_monic p h hn hp
  have hd := (original_squeezing p h hn hp).2
  letI := FiniteDimensional.of_finrank_pos (K := ℂ) (V := squeezedSinglets h p) (by omega)
  have hr : LinearMap.range (rootFunctional h p) = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro c
    exact ⟨c • f,by rw [map_smul,hf,smul_eq_mul,mul_one]⟩
  have hk := LinearMap.finrank_range_add_finrank_ker (rootFunctional h p)
  rw [hr,finrank_top,Module.finrank_self] at hk
  refine ⟨by omega,f,hf,?_⟩
  intro g
  rw [LinearMap.mem_ker,map_sub,hf,sub_eq_zero]

end FQHEResearch.JainA08Normalization

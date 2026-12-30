import FQHEResearch.JainA09Descendants

/-! Paper I, §28. Dimension of an invariant subspace counted by
multiplets with their full magnetic multiplicities. -/

namespace FQHEResearch.JainA09Multiplets
open FQHEResearch Module
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02FluxEigen
open JainA02LadderAlgebra JainA02FluxOperators JainA02FluxBasis JainA02UnitaryHighestSpan
open JainA01HighestProjection JainA09Profile JainA09Ladder JainA09Pole
open JainA09Invariant JainA09Descendants JainA09OrthogonalSum

variable {N M : ℕ} {S : Finset (Fin (N+1))} {U : Submodule ℂ (H N M)}

abbrev Index (b : ℕ) := Σ m : Fin (b/2+1), Fin (b-2*m.val+1)

theorem index_ne {b : ℕ} {i j : Index b} (h : i ≠ j) :
    i.1.val ≠ j.1.val ∨ i.2.val ≠ j.2.val := by
  obtain ⟨m,r⟩ := i
  obtain ⟨n,s⟩ := j
  simp only
  by_cases he : m = n
  · subst n
    exact Or.inr fun hr => h (by rw [Fin.ext hr])
  exact Or.inl (fun hm => he (Fin.ext hm))

theorem multiplet_dimension (hU : Invariant S U) :
    finrank ℂ U = ∑ m ∈ Finset.range (S.card*M/2+1),
      (S.card*M-2*m+1) * finrank ℂ (highest S U m) := by
  let b := S.card*M
  let T := fun i : Index b => down S U i.1.val i.2.val
  have he : finrank ℂ U = ∑ i : Index b, finrank ℂ (highest S U i.1.val) := by
    refine count (V:=fun i : Index b => highest S U i.1.val) T U ?_ ?_ ?_ ?_
    · intro i
      apply down_injective
      change 2*i.1.val+i.2.val ≤ b
      have hm := i.1.isLt
      have hr := i.2.isLt
      omega
    · intro i j hij x y
      unfold T
      rw [down_eq,down_eq]
      exact down_orthogonal x.prop.2 y.prop.2 _ _ (index_ne hij)
    · intro i x
      unfold T
      rw [down_eq]
      exact descent_mem _ _ hU.lower _ x.prop.1 _
    · intro W hw
      apply invariant_induction hU
      intro f m hn hf hr hz r
      by_cases hd : descent (lowerFlux S) r f = 0
      · rw [hd,(physicalEquiv N M).map_zero]
        exact W.zero_mem
      have hm : 2*m+r ≤ b := (ladder_nonzero hn hr hz).mp hd
      let i : Index b := ⟨⟨m,by omega⟩,⟨r,by simp only; omega⟩⟩
      have h := hw i ⟨physicalEquiv _ _ f,hf,(peak_flux f _ _).mpr ⟨hr,hz⟩⟩
      unfold T at h
      rw [down_eq,transported_descent] at h
      exact h
  rw [he,Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,b]

end FQHEResearch.JainA09Multiplets

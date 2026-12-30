import FQHEResearch.LaughlinE05Detection
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace FQHEResearch.LaughlinE05
open Finset
noncomputable section

variable {K : Type} [Field K] [CharZero K] {r L : ℕ}

omit [CharZero K] in
theorem component_sum (f : Fin (L+1) → K) (i : Fin (L+1)) :
    part (L+i.val:ℕ) (∑ j, f j • classes (seriesH K r) r L j.val) =
      f i • classes (seriesH K r) r L i.val := by
  rw [map_sum,sum_eq_single i]
  · rw [map_smul]
    exact congrArg (fun x => f i • x)
      (pure_gen K r r (L+i.val)).weightedHomogeneousComponent_same
  · intro j _ hji
    have h : ((L+i.val:ℕ):ℤ) ≠ (L+j.val:ℕ) := by omega
    rw [map_smul]
    change f j • part _ (gen K r r (L+j.val)) = 0
    rw [show part (L+i.val:ℕ) (gen K r r (L+j.val)) = 0 from
      (pure_gen K r r (L+j.val)).weightedHomogeneousComponent_ne _ h,smul_zero]
  · simp

theorem test_sum (hr : 2 ≤ r) (f : Fin (L+1) → K)
    (hf : (∑ j, f j • classes (seriesH K r) r L j.val) ∈ topExterior (seriesH K r) r L)
    (i : Fin (L+1)) : f i = 0 := by
  let n : ℤ := (L+i.val:ℕ)
  have hz := exterior_le_test (n := n) hr hf 1
  rw [one_mul] at hz
  have hw := (test_class (L := L) hr i.val (1 : Coord K)).smul (f i)
  rw [one_mul, show part 0 (1 : Coord K) = 1 from
    (MvPolynomial.isWeightedHomogeneous_one K wt).weightedHomogeneousComponent_same,
    map_one,mul_one] at hw
  have hc : part n (f i • classes (seriesH K r) r L i.val) =
      part n (∑ j, f j • classes (seriesH K r) r L j.val) := by
    rw [component_sum,map_smul]
    exact congrArg (fun x => f i • x)
      (pure_gen K r r (L+i.val)).weightedHomogeneousComponent_same
  apply hw.unique (by omega) (by omega)
  obtain ⟨g,hg,he,hg'⟩ := hz
  exact ⟨g,hg,he.trans hc.symm,hg'⟩

/-- The distinct classes g_L through g_{2L} remain independent
after imposing all propagated relations, even in the enlarged ring. -/
theorem top_independent (K : Type) [Field K] [CharZero K] (hr : 2 ≤ r) (L : ℕ) :
    LinearIndependent K (fun i : Fin (L+1) =>
      Ideal.Quotient.mkₐ K (topExterior (seriesH K r) r L)
        (classes (seriesH K r) r L i.val)) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf
  apply test_sum hr f
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mkₐ K (topExterior (seriesH K r) r L) _ = 0
  simpa only [map_sum,map_smul] using hf

end
end FQHEResearch.LaughlinE05

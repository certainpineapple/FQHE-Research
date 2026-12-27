import FQHEResearch.JainA06Minimum

/-! §14. The same minimum when every listed local multiplet is
required to be nonzero and carry the physical exchange statistics. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA01LocalStatistics JainA01LocalRieszDirection JainA01PhysicalPermutations

variable {k M p : ℕ}

def Physical (p : ℕ) (q : Direction k M) :=
  ∀ σ : Equiv.Perm (Fin (k+1)), permH σ q.v = (((Equiv.Perm.sign σ:ℤ):ℂ)^(p-1)) • q.v

theorem physical_descendants {q : Direction k M} (h : Physical p q) (r : ℕ)
    (σ : Equiv.Perm (Fin (k+1))) :
    permH σ (descendant q r) = (((Equiv.Perm.sign σ:ℤ):ℂ)^(p-1)) • descendant q r := by
  unfold descendant
  induction r with
  | zero => exact h σ
  | succ r ih => rw [descent,permH_lower,ih,map_smul]

theorem physical_realize {f : P k} (hf : Statistics p f) (σ : Equiv.Perm (Fin (k+1))) :
    permH σ (realize M f) = (((Equiv.Perm.sign σ:ℤ):ℂ)^(p-1)) • realize M f := by
  classical
  unfold realize
  split
  · rename_i h
    unfold permH
    rw [transport_apply,permFlux_of_parity (p:=p) (⟨f,h⟩ : FluxSpace k M) hf,map_smul]
  · rw [map_zero,smul_zero]

theorem reduced_physical (hp : 1 ≤ p) (M : ℕ) (i : Index p) :
    Physical p (reduced hp M i).dir := by
  rcases i with i|i
  · have hd : pairDeficit p i % 2 = (p-1)%2 := by unfold pairDeficit; omega
    exact physical_realize (Delta_stats hd)
  · fin_cases i
    · exact physical_realize (column_spec hp (n:=2) (by decide) (by decide)).2.1.stats
    · exact physical_realize (column_spec hp (n:=3) (by decide) (by decide)).2.1.stats
    · exact physical_realize (column_spec hp (n:=4) (by decide) (by decide)).2.1.stats
    · exact (exchange_mem p M _).mp (localDirection_mem p M).2

def physicalCounts (p M : ℕ) : Set ℕ :=
  {r | ∃ (I : Type) (inst : Fintype I) (L : I → Term M),
    letI := inst
    Fintype.card I = r ∧ (∀ i, (L i).dir.v ≠ 0 ∧ Physical p (L i).dir) ∧ EqualKernels p L}

theorem minimum_physical (hp : 1 ≤ p) (hm : 5*p+1 ≤ M) :
    IsLeast (physicalCounts p M) ((p-1)/2 + 4) := by
  refine ⟨⟨Index p,inferInstance,reduced hp M,reduced_count p,
    fun i => ⟨reduced_nonzero hp hm i,reduced_physical hp M i⟩,reduced_matches hp M⟩,?_⟩
  rintro _ ⟨I,hI,L,rfl,_,he⟩
  exact equal_kernel_lower_bound hp hm he


end FQHEResearch.JainA06

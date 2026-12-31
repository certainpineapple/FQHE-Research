import FQHEResearch.JainJK02Original

open scoped BigOperators
namespace FQHEResearch.JainJK02FourBoundary
open JainJK02LiteralHamiltonian JainJK02WeightedLower JainJK02NormalizedMultiplet
open JainA06 JainA02PhysicalHilbert JainA02RelativeIdeal JainA02FluxBasis
open JainA02FourBoundary JainA02FourCompletion JainA02PhysicalH0 JainFourCommonFlux

/-- No six-particle subset exists on this separate zero-effective
flux shell. The literal six-multiplet penalty is identically zero. -/
theorem literalH_four_eq_lower (p M : ℕ) (t : ℂ) (V : ℕ→ℕ→ℝ) (g6 : ℝ) :
    literalH (N:=3) (M:=M) p t V g6=weightedLower p V := by
  unfold literalH
  have h : ∑ S:Finset (Fin 4),(g6:ℂ)•onSubset (directionAt p M t) S=0 := by
    apply Finset.sum_eq_zero
    intro S _
    have hc : S.card≤4 := by simpa using Finset.card_le_univ S
    have hn : S.card≠6 := by omega
    simp [onSubset,hn]
  rw [h,add_zero]

theorem literalH_four_line (p : ℕ) (hp : 0<p) (t : ℂ) (V : ℕ→ℕ→ℝ) (g6 : ℝ)
    (hV : ∀ j,2≤j→j≤5→∀ a<cutoff p j,0<V j a)
    (f : FluxSpace 3 (p*3))
    (hpar : ∀ σ : Equiv.Perm (Fin 4),MvPolynomial.rename σ f.val=
      (((Equiv.Perm.sign σ:ℤ):P 3)^(p-1))*f.val) :
    literalH p t V g6 (physicalEquiv _ _ f)=0 ↔ ∃ a:ℂ,f.val=a•nativeFour p := by
  rw [literalH_four_eq_lower,weightedLower_zero_iff p V hV]
  constructor
  · intro hz
    obtain ⟨a,ha⟩:=(four_physical_unique p hp (fun _=>1) (by intros; norm_num) f).mp ⟨hpar,hz⟩
    exact ⟨a,ha.symm⟩
  · rintro ⟨a,ha⟩
    exact ((four_physical_unique p hp (fun _=>1) (by intros; norm_num) f).mpr ⟨a,ha.symm⟩).2

end FQHEResearch.JainJK02FourBoundary

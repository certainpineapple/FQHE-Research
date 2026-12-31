import FQHEResearch.ChargedB09OriginalFinite
import FQHEResearch.ChargedB09X21PureShell

/-! Final literal Hilbert statement for X.21. This combines the
actual finite rank table, pure-shell saturation, positive coupling
independence and the equivariant quotient ladders. In particular,
the extra singlet is lifted back to the true sphere Hilbert space,
with its polynomial in the pure (2,2) exterior synthesis range. -/
namespace FQHEResearch.ChargedB09
open Module Promotion ChargedB06 JainA02PhysicalHilbert
open Electronic
open Exciton (polynomial polynomial_injective)
noncomputable section

theorem X21_double_singlet_physical :
    ∃ x : H 7 17, x∈X21Full ∧ x∈peaks ambient 68 ∧
      polynomial 7 17 x∈LinearMap.range (exteriorSynthesis 2 2) ∧
      x∈jointPhysical (shellCut 2 2) ∧ x∉X21Single := by
  obtain ⟨y,hyRange,hyFull,hyFlat,hyStage,hyOut⟩ := literal_double_singlet
  have hm : X21Full.map (polynomial 7 17)=full :=
    physical_kernel (fun _ _ _ => zero_lt_one) zero_lt_one
  rw [← hm] at hyFull
  obtain ⟨x,hx,rfl⟩ := hyFull
  obtain ⟨z,hz,hzx⟩ := hyFlat
  have he : z=x := polynomial_injective 7 17 hzx
  subst z
  have hcut : polynomial 7 17 x∈shellCut 2 2 := by
    rw [shellCut_eq_cut 2 2 le_rfl]
    exact hyStage.2
  refine ⟨x,hx,hz,hyRange,⟨hx,hcut⟩,?_⟩
  intro hs
  apply hyOut
  refine ⟨?_,?_⟩
  · exact hyStage.1
  · exact shellCut14_le_unrestricted 1 hs.2

theorem original_X21_physical {g : ℕ → ℝ} {g6 : ℝ}
    (hg : ∀ j,2≤j → j≤5 → 0<g j) (h6 : 0<g6) :
    eight 2 g g6 = X21Full ∧
    finrank ℂ X21Ordinary=45 ∧ finrank ℂ X21Depth2=54 ∧
    jointPhysical (shellCut 1 3)=X21Single ∧
    finrank ℂ X21Single=59 ∧ finrank ℂ X21Full=60 ∧
    SpinSum [4,4,3,2,2,2,1,0,0] X21Ordinary ∧
    X21Quotient X21Depth2 X21Ordinary [0,1,2] ∧
    X21Quotient X21Single X21Depth2 [2] ∧
    X21Quotient X21Full X21Single [0] ∧
    (∃ x : H 7 17, x∈X21Full ∧ x∈peaks ambient 68 ∧
      polynomial 7 17 x∈LinearMap.range (exteriorSynthesis 2 2) ∧
      x∈jointPhysical (shellCut 2 2) ∧ x∉X21Single) :=
  ⟨X21_positive_kernel hg h6,X21_dim0,X21_dim1,X21Single_pure_shell3,
    X21_dim2,X21_dim3,X21_ordinary_spin,X21_quotient_spins.1,
    X21_quotient_spins.2.1,X21_quotient_spins.2.2,X21_double_singlet_physical⟩

end
end FQHEResearch.ChargedB09

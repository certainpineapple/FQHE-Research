import FQHEResearch.ChargedB09OriginalPhysical

/-! Explicit identification of the first and fourth literal X.21
spaces, so the final physical statement does not merely assert the
dimension of the ambient zero-mode space. -/
namespace FQHEResearch.ChargedB09
open Module Promotion ChargedB06 JainA02PhysicalHilbert
open Electronic
open Exciton (polynomial polynomial_injective)
noncomputable section

theorem X21Ordinary_eq_shell : jointPhysical (shellCut 0 14)=X21Ordinary := by
  have hW : shellCut 0 14=Exciton.ordinary 2 3 7 := by
    rw [shellCut14_eq_unrestricted,F_zero (p:=2) (m:=3) (k:=7) (by decide) (by decide)]
  rw [hW]
  apply le_antisymm
  · intro x hx
    exact hx.2
  · intro x hx
    exact ⟨Shell.cf_le (p:=2) (by decide) (fun _ _ _=>zero_lt_one) zero_lt_one hx,hx⟩

theorem X21Double_eq_full : jointPhysical (shellCut 2 14)=X21Full := by
  have hChart : (jointPhysical (shellCut 2 14)).map (polynomial 7 17)=full := by
    rw [jointPhysical_chart,shellCut14_eq_unrestricted]
    exact double_unrestricted_eq_full
  apply le_antisymm inf_le_left
  intro x hx
  have hxChart : polynomial 7 17 x∈full := by
    rw [← physical_kernel (g:=fun _=>1) (g6:=1) (fun _ _ _=>zero_lt_one) zero_lt_one]
    exact ⟨x,hx,rfl⟩
  rw [← hChart] at hxChart
  obtain ⟨y,hy,he⟩ := hxChart
  exact (polynomial_injective 7 17 he) ▸ hy

/-- All four rows of X.21 using the original physical zero-mode
space and unrestricted pure-shell sectors. -/
theorem X21_all_rows_physical {g : ℕ→ℝ} {g6 : ℝ}
    (hg : ∀ j,2≤j → j≤5 → 0<g j) (h6 : 0<g6) :
    eight 2 g g6=X21Full ∧
    jointPhysical (shellCut 0 14)=X21Ordinary ∧ finrank ℂ X21Ordinary=45 ∧
    finrank ℂ X21Depth2=54 ∧
    jointPhysical (shellCut 1 3)=X21Single ∧ finrank ℂ X21Single=59 ∧
    jointPhysical (shellCut 2 14)=X21Full ∧ finrank ℂ X21Full=60 ∧
    SpinSum [4,4,3,2,2,2,1,0,0] X21Ordinary ∧
    X21Quotient X21Depth2 X21Ordinary [0,1,2] ∧
    X21Quotient X21Single X21Depth2 [2] ∧
    X21Quotient X21Full X21Single [0] ∧
    (∃ x : H 7 17, x∈X21Full ∧ x∈peaks ambient 68 ∧
      polynomial 7 17 x∈LinearMap.range (exteriorSynthesis 2 2) ∧
      x∈jointPhysical (shellCut 2 2) ∧ x∉X21Single) :=
  ⟨X21_positive_kernel hg h6,X21Ordinary_eq_shell,X21_dim0,X21_dim1,
    X21Single_pure_shell3,X21_dim2,X21Double_eq_full,X21_dim3,
    X21_ordinary_spin,X21_quotient_spins.1,X21_quotient_spins.2.1,
    X21_quotient_spins.2.2,X21_double_singlet_physical⟩

end
end FQHEResearch.ChargedB09

import FQHEResearch.ChargedF03Rows
import FQHEResearch.ChargedF03Endpoint

/-! F.1 with the genuine Eq. (24) zero modes. In polynomial coordinates
the two-to-five-body conditions reside in K. The six-body directions are
the actual sphere maps, retaining the individual orbital weights. -/

namespace FQHEResearch.ManyHoles
open JainA02FluxBasis JainA02RelativeIdeal JainA02PhysicalHilbert
open JainA01OriginalHamiltonian JainA05LocalKernel JainA05LocalOrders
open JainA08Occupation JainA05LocalRows

noncomputable def zeroMode (k M p : ℕ) : Submodule ℂ (P k) :=
  K k p ⊓ (⨅ S : Finset (Fin (k+1)),
    LinearMap.ker ((QAt p S).comp (physicalEquiv k M).toLinearMap)).map
      (FluxSpace k M).subtype

variable {k M p : ℕ}

theorem zeroMode_iff {f : P k} :
    f ∈ zeroMode k M p ↔ f ∈ K k p ∧
      ∃ h : f ∈ FluxSpace k M, ∀ S, QAt p S (physicalEquiv k M ⟨f,h⟩) = 0 := by
  constructor
  · rintro ⟨hf,⟨f,h⟩,hv,rfl⟩
    exact ⟨hf,h,(Submodule.mem_iInf _).mp hv⟩
  · rintro ⟨hf,h,hv⟩
    exact ⟨hf,⟨f,h⟩,(Submodule.mem_iInf _).mpr hv,rfl⟩

theorem physical_iff (f : FluxSpace k M) (g : ℕ → ℝ) (g₆ : ℝ)
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg₆ : 0 < g₆) :
    f.val ∈ zeroMode k M p ↔ Statistics p f.val ∧
      originalH p g g₆ (physicalEquiv k M f) = 0 := by
  rw [zeroMode_iff,K_physical p g hg f,originalH_zero_iff p g g₆ hg hg₆,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun ⟨_,hv⟩ => hv,fun hv => ⟨f.prop,hv⟩⟩

theorem capped_le_zeroMode (hp : 1 ≤ p) :
    U k p ⊓ FluxSpace k M ≤ zeroMode k M p := by
  rintro f ⟨hf,hM⟩
  exact zeroMode_iff.mpr ⟨U_le_K _ _ hp hf,hM,six_zero hp ⟨f,hM⟩ hf⟩

noncomputable def Z (s h p : ℕ) := zeroMode (q s h) (flux s h p) p

theorem W_le_Z (s h p : ℕ) (hp : 1 ≤ p) : W s h p ≤ Z s h p :=
  capped_le_zeroMode hp

theorem CF_le_Z (s h p : ℕ) (hp : 1 ≤ p) : CF s h p ≤ Z s h p :=
  (CF_le_W s h p).trans (W_le_Z s h p hp)

end FQHEResearch.ManyHoles

import FQHEResearch.StaticD03TKPlanar
import FQHEResearch.StaticD03Mixed

/-! The TK specialization of the four-energy limit. All local
positive definiteness and stationarity checks are discharged with
the explicit Slater matrices. -/

namespace FQHEResearch.StaticD03.TK
open Block Filter Topology
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {A : Block (Fin 19)} {B : Block (Fin 6)} {U : Block ι} {V : Block κ}

structure TKData (A : Block (Fin 19)) (B : Block (Fin 6)) : Prop where
  north_low : A.low = {0}
  south_low : B.low = {0}
  north_input : A.input = basis
  south_input : B.input = basis
  north_metric : A.metric 0 = northMass
  south_metric : B.metric 0 = southMass
  north_contact : A.contact 0 = trimer
  south_contact : B.contact 0 = dimer

theorem mass_north : mass northMass basis = 2 := by
  have hg : g 0 = 2 := by decide +kernel
  simp [mass, basis, northMass, hg, ite_pow, mul_ite]

theorem mass_south : mass southMass basis = 1 := by
  have hh : h 0 = 1 := by decide +kernel
  simp [mass, basis, southMass, hh, ite_pow, mul_ite]

theorem plane_tk (C : TKData A B) :
    plane A B - A.alone = 54130344250743 / 935358180945625 := by
  unfold plane alone internal allowed Block.normSq
  rw [C.north_low, C.south_low, C.north_input, C.south_input, C.north_metric, C.south_metric,
    C.north_contact, C.south_contact, mass_north, mass_south, ← planar_difference]
  ring

theorem tk_limit (C : TKData A B) (hu : U.contact 0 U.input = 0)
    (hv : V.contact 0 V.input = 0)
    (E₁₁ : Exterior (Fin 19 → Fin 6 → ℝ)) (E₁₀ : Exterior (Fin 19 → κ → ℝ))
    (E₀₁ : Exterior (ι → Fin 6 → ℝ)) (E₀₀ : Exterior (ι → κ → ℝ)) :
    Tendsto (mixed A B U V E₁₁ E₁₀ E₀₁ E₀₀) atTop (𝓝 (54130344250743 / 935358180945625)) := by
  have hp : Strict (A.contact 0) := by
    intro x hx
    rw [C.north_contact, trimer_eq]
    exact div_pos (north_strict x hx) (by norm_num)
  have hb : B.HasZeroLift := by
    unfold HasZeroLift
    rw [C.south_low, C.south_input, C.south_contact]
    exact ⟨yB, south_null.1, by rw [dimer_eq, south_null.2, zero_div]⟩
  rw [← plane_tk C]
  exact mixed_limit A B U V E₁₁ E₁₀ E₀₁ E₀₀ hp hb hu hv

end
end FQHEResearch.StaticD03.TK
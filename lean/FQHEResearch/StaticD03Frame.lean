import FQHEResearch.StaticD03JetArray
import FQHEResearch.StaticD03Projection
import FQHEResearch.StaticD03Polar

/-! The D.9 test in arbitrary real orbital coordinates. The metric on
the jet coefficients can be any positive definite one. No assumption
on the kernel of the contact operator is needed. -/

namespace FQHEResearch.StaticD03.Plane
open MvPolynomial
noncomputable section

variable {ι : Type} [Fintype ι] {n d l : ℕ} {A : Block ι}

def RealWave (F : Wave n) := ∀ s, MvPolynomial.map (starRingEnd ℂ) (F s) = F s

theorem lifted_real (l : ℕ) : RealWave (lifted l) := by
  intro s
  unfold lifted lift multiplier delta JainDifferencePrime.difference
  split_ifs <;> simp [map_ofNat]

/-- Coefficient description of the homogeneous two-level sector. -/
structure Frame (l n d : ℕ) (A : Block ι) where
  wave : (ι → ℝ) → Wave (n+1)
  zero : wave 0 = 0
  injective : Function.Injective wave
  stats : ∀ x, Statistics l (wave x)
  degree : ∀ x, Degree d (wave x)
  complete : ∀ F : Wave (n+1), RealWave F → Statistics l F → Degree d F →
    ∃ x, wave x = F
  gram : Jets (n+1) l → ℝ
  origin : gram 0 = 0
  definite : ∀ z, z ≠ 0 → 0 < gram z
  formula : ∀ x, A.contact 0 x = gram (channels l (wave x))

namespace Frame

theorem kernel (C : Frame l n d A) (x : ι → ℝ) :
    A.contact 0 x = 0 ↔ Zero l (C.wave x) := by
  rw [C.formula, ← channels_zero_iff]
  exact ⟨fun h => by_contra fun hn => (C.definite _ hn).ne' h,
    fun h => by rw [h, C.origin]⟩

theorem trimer (C : Frame l 2 (3*l) A) : Strict (A.contact 0) := by
  intro x hx
  apply lt_of_le_of_ne (A.planar.nonneg x)
  intro h
  apply hx
  apply C.injective
  rw [C.zero]
  exact trimer_zero (C.stats x) (C.degree x) ((C.kernel x).mp h.symm)

theorem lower_pair (C : Frame (l+2) 1 l A) : Strict (A.contact 0) := by
  intro x hx
  apply lt_of_le_of_ne (A.planar.nonneg x)
  intro h
  apply hx
  apply C.injective
  rw [C.zero]
  exact dimer_zero (C.stats x) (C.degree x) ((C.kernel x).mp h.symm)

theorem pair_lift (C : Frame l 1 l A)
    (hP : ∀ x, project (C.wave x) = delta^l → x ∈ fixed A.low A.input) :
    A.HasZeroLift := by
  obtain ⟨x,hx⟩ := C.complete _ (lifted_real l) (lifted_statistics l) (lifted_degree l)
  refine ⟨x, hP x ?_, (C.kernel x).mpr ?_⟩
  · rw [hx, lifted_project]
  · rw [hx]
    exact lifted_zero l

theorem pair_bare (C : Frame l 1 l A) (h : C.wave A.input = pure (delta^l)) :
    0 < A.contact 0 A.input := by
  apply lt_of_le_of_ne (A.planar.nonneg _)
  intro he
  apply active_pair_not_zero l
  rw [← h]
  exact (C.kernel _).mp he.symm

end Frame
end
end FQHEResearch.StaticD03.Plane
import FQHEResearch.StaticD03EnergyZero
import FQHEResearch.StaticD03ProjectionRow
import FQHEResearch.StaticD03Vandermonde
import FQHEResearch.StaticD03Mixed

/-! The four complete angular sectors of D.7. The basis and the orbital
coefficient vector are chosen only once, independently of the flux. -/

namespace FQHEResearch.StaticD03.Chart
open Plane Block
noncomputable section

variable {n l d : ℕ} {ι : Type} [Fintype ι]

structure Sector (l d : ℕ) (f : P (n+1)) (ι : Type) [Fintype ι] where
  words : ι → Word (n+1)
  basis : Basis l d words
  input : ι → ℝ
  low : Low (lowest words) input
  visible : ∃ i ∈ lowest words, input i ≠ 0
  polynomial : wave (l+1) words input = Plane.pure f

namespace Sector

def make {f : P (n+1)} (u : ι → Word (n+1)) (hu : Basis l d u) (hf : Input l d f) :
    Sector l d f ι where
  words := u
  basis := hu
  input := layer u (Plane.pure f) 0
  low := layer_low _ _
  polynomial := hu.pure_wave hf.stats hf.degree hf.real
  visible := by
    by_contra! h
    have he : layer u (Plane.pure f) 0 = 0 := by
      funext i
      by_cases hi : i ∈ lowest u
      · exact h i hi
      · exact layer_low _ _ i hi
    have hz := hu.pure_wave hf.stats hf.degree hf.real
    rw [he, wave_zero] at hz
    have ht := congrFun hz (fun _ => false)
    apply hf.nonzero
    simpa [Plane.pure] using ht.symm

variable {f : P (n+1)}

def localBlock (A : Sector l d f ι) : Block ι :=
  orbitalBlock (l+1) A.words A.input A.low A.visible

theorem contact_zero (A : Sector l d f ι) (x : ι → ℝ) :
    A.localBlock.contact 0 x = 0 ↔ Zero l (wave (l+1) A.words x) :=
  energy_zero_iff _ _

theorem inactive (A : Sector l d f ι) (hz : Zero l (Plane.pure f)) :
    A.localBlock.contact 0 A.localBlock.input = 0 :=
  (A.contact_zero A.input).mpr (by rw [A.polynomial]; exact hz)

theorem north_strict (A : Sector l (3*l) (vandermonde^l) ι) :
    Strict (A.localBlock.contact 0) :=
  trimer_strict A.words A.basis.degree A.basis.separated

theorem south_contact (B : Sector l l (delta^l) ι) :
    0 < B.localBlock.contact 0 B.localBlock.input := by
  apply lt_of_le_of_ne (B.localBlock.planar.nonneg _)
  intro h
  have hz := (B.contact_zero B.input).mp h.symm
  rw [B.polynomial] at hz
  exact active_pair_not_zero l hz

theorem south_lift (B : Sector l l (delta^l) ι) : B.localBlock.HasZeroLift := by
  obtain ⟨x,hx⟩ := B.basis.span (lifted_statistics l) (lifted_degree l) (lifted_real l)
  refine ⟨x, project_fixed B.basis.separated B.input x ?_, (B.contact_zero x).mpr ?_⟩
  · rw [hx, lifted_project, B.polynomial]
  · rw [hx]
    exact lifted_zero l

end Sector
end
end FQHEResearch.StaticD03.Chart
import FQHEResearch.StaticD06Projection
import FQHEResearch.StaticD06Width

/-! Realization of both matching endpoints in the physical polynomial
space at each sufficiently large relative degree M. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 MvPolynomial
noncomputable section

variable {p M : ℕ}

theorem swap_synth_pairing (hm : 2*cutoff p < M) {x : Band}
    (hx : Statistics p (M%2) x) {i l : Fin 4} (hi : i ≠ l)
    {s : Slot} (hs : s ∈ slots p) :
    pairing M (basis M s) (rename (Equiv.swap i l) (synth p M x)) =
      pairing M (basis M s) (C (phase (p-1)) * synth p M x) := by
  rcases s with ⟨t,j,k⟩
  obtain ⟨f,hf⟩ := swap_frame i l t
  have hh : moved f j k ∈ slots p := (move_slots _ _ _ _).mpr (mem_slots.mp hs)
  have hc := (hx.covariant (by omega : cutoff p ≤ M)).2 f j k
  rw [oriented_factor,swap_character hi hf,mul_assoc,← hx.permute] at hc
  rw [swap_pairing,change_basis (Equiv.swap i l).injective hf,pairing_left,star_factor,
    pairing_mul,pairing_synth hm x hs,pairing_synth hm x hh,hc]

theorem synth_physical (hm : 2*cutoff p < M) {x : Band}
    (hx : Statistics p (M%2) x) : Physical p (synth p M x) := by
  intro i l hi
  have he : project p M (rename (Equiv.swap i l) (synth p M x)) =
      project p M (C (phase (p-1)) * synth p M x) := by
    unfold project
    exact Finset.sum_congr rfl fun s hs => by rw [swap_synth_pairing hm hx hi hs]
  rw [project_swap hm,project_scale,project_synth hm] at he
  simpa only [phase,map_pow,map_neg,map_one] using he

def physicalValues (p M : ℕ) (energy : P 4 → ℝ) : Set ℝ :=
  {t | ∃ f, Relative 4 M f ∧ Physical p f ∧ 0 < fockMass M f ∧
    t = energy f / fockMass M f}

def separated (p M : ℕ) (f : P 4) := bandEnergy p (analyze p M f)

theorem separated_mem (hm : 2*cutoff p < M) {f : P 4}
    (hf : Physical p f) (hn : 0 < fockMass M f) :
    separated p M f / fockMass M f ∈ matchingValues p (M%2) :=
  ⟨_,physical_statistics hf (by omega : cutoff p ≤ M),_,hn,bessel hm f,rfl⟩

theorem realize (hm : 2*cutoff p < M) {a b : ℕ} (h : Fits p (M%2) a b) :
    ∃ f, Relative 4 M f ∧ Physical p f ∧ 0 < fockMass M f ∧
      fockMass M f = bandMass p (mode p (M%2) a b) ∧
      separated p M f = bandEnergy p (mode p (M%2) a b) := by
  have hx := mode_statistics h
  exact ⟨_,synth_relative (by omega : cutoff p ≤ M) _,synth_physical hm hx,
    (mode_pos h).trans_eq (synth_mass hm _).symm,synth_mass hm _,
    congrArg (bandEnergy p) (analyze_synth hm hx)⟩

end
end FQHEResearch.StaticD06

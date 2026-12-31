import FQHEResearch.StaticD07Descent
import FQHEResearch.StaticD07FrameContact
import FQHEResearch.StaticD07Contact

/-! Rationality in the actual occupation basis. The input is obtained
from an integral polynomial before dividing by the stabilizer order. -/

namespace FQHEResearch.StaticD07.FromQ
open StaticD03 StaticD03.Chart StaticD03.Plane MvPolynomial
noncomputable section

variable {s n l d : ℕ} {ι : Type} [Fintype ι]

theorem metric_rat (u : Word s) : FromQ (metric u 0) := by
  rw [metric_zero]
  exact (nat _).mul (prod fun _ => nat _)

theorem labelled_rat (p : ℕ) (u v : Word s) : FromQ (labelled p u v 0) := by
  unfold labelled
  apply sum
  intro e
  refine mul ⟨_,Q.contact_cast p _ _⟩ (prod fun i => ?_)
  unfold spectator
  split_ifs
  · exact one
  · rw [normSq_zero]
    exact nat _
  · exact zero

theorem entry_rat (p : ℕ) (u v : Word s) : FromQ (entry p u v 0) := by
  unfold entry
  refine div (sum fun σ => sum fun τ => ?_) (nat _)
  exact ((pow (int _) _).mul (pow (int _) _)).mul (labelled_rat _ _ _)

def integral (f : P s) := ∃ F : MvPolynomial (Fin s) ℤ, MvPolynomial.map (Int.castRingHom ℂ) F = f

theorem integral_A (r : ℕ) : integral (vandermonde ^ r) := by
  refine ⟨(∏ i, (X (edge i).2 - X (edge i).1)) ^ r, ?_⟩
  simp [vandermonde, factor, JainDifferencePrime.difference]

theorem integral_B (r : ℕ) : integral (delta ^ r) := by
  refine ⟨(X 1 - X 0) ^ r, ?_⟩
  simp [delta, JainDifferencePrime.difference]

omit [Fintype ι] in
theorem layer_rat (u : ι → Word (n+1)) {f : P (n+1)} (hf : integral f) (i : ι) :
    FromQ (layer u (Plane.pure f) 0 i) := by
  obtain ⟨F,rfl⟩ := hf
  rw [layer]
  split
  · apply div _ (nat _)
    rw [Chart.read, Plane.pure]
    split
    · rw [coeff_map]
      simpa using int (MvPolynomial.coeff (powersOf (u i)) F)
    simpa using zero
  exact zero

theorem input_rat {f : P (n+1)} (A : Chart.Sector l d f ι) (hf : integral f)
    (hi : Chart.Input l d f) (i : ι) : FromQ (A.input i) := by
  have he : A.input = layer A.words (Plane.pure f) 0 :=
    independent A.basis.separated (A.polynomial.trans
      (A.basis.pure_wave hi.stats hi.degree hi.real).symm)
  rw [he]
  exact layer_rat _ hf i

end
end FQHEResearch.StaticD07.FromQ

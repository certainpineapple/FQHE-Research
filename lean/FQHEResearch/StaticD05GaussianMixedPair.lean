import FQHEResearch.StaticD05GaussianFive

/-! Mixed centre powers in the actual arbitrary-particle Gaussian
measure. Existing holomorphic Fischer integration suffices: move
each antiholomorphic power to the opposite argument. -/
namespace FQHEResearch.StaticD05.Sector
open MeasureTheory StaticD03.Plane StaticD01 MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section

variable {n : ℕ}

def barGuiding (i : Fin n) (a : ℕ) (f : P n) (u : Sample n) : ℂ :=
    star (evaluate u (X i))^a * evaluate u f

theorem bar_guiding_product (i : Fin n) (a b : ℕ) (f g : P n) :
    (fun u => star (barGuiding i a f u) * barGuiding i b g u) =
      product (X i^b*f) (X i^a*g) := by
  funext u
  simp only [barGuiding,product,map_mul,map_pow,star_mul',star_pow,star_star]
  ring

theorem bar_guiding_integrable (i : Fin n) (a b : ℕ) (f g : P n) :
    Integrable (fun u => star (barGuiding i a f u) * barGuiding i b g u) (sphere n) := by
  rw [bar_guiding_product]
  exact (identified _ _).1

theorem bar_guiding_inner (i : Fin n) (a b : ℕ) (f g : P n) :
    (∫ u, star (barGuiding i a f u) * barGuiding i b g u ∂sphere n) =
      ⟪X i^b*f,X i^a*g⟫_ℂ := by
  change (∫ u, (fun u => star (barGuiding i a f u) * barGuiding i b g u) u ∂sphere n) = _
  rw [bar_guiding_product]
  exact (identified _ _).2

end
end FQHEResearch.StaticD05.Sector

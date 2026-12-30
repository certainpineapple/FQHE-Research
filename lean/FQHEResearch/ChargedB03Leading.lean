import FQHEResearch.ChargedB03Factor14
import FQHEResearch.ChargedB03SixComparison

/-! The six-particle leading term of a paired restriction is the
quadratic velocity jet times a scalar exterior factor. -/

open Polynomial
namespace FQHEResearch.SingleHole
open JainA02GroupingShiftBridge JainA02FiveShiftFactors JainA02FiveResidualCancel

variable {k s : ℕ} {q : Sites k s} {z : Point k s}

noncomputable def internal (v x y : ℂ) :=
  v^6 * ((0-x)^2 * (0-y)^2 * ((v-x)^2 * (v-y)^2)) * (y-x)^2

theorem Sites.line_inside (hz : q.joined z) (v x y : ℂ) :
    line z (q.velocity 0 v x y) q.inside = X^16 * C (internal v x y) := by
  simp only [Sites.inside,Sites.cross,map_mul,map_pow,map_sub,line_X]
  simp only [Sites.velocity,if_true,if_neg q.ij.symm,if_neg q.tu.symm,← hz.1,← hz.2.1,← hz.2.2,
    add_sub_add_left_eq_sub,map_zero,zero_mul,sub_zero,internal]
  simp only [map_mul,map_pow,map_sub,map_zero,← sub_mul,mul_pow]
  ring

theorem coeff_lead (F G : ℂ[X]) (h0 : F.coeff 0 = 0) (h1 : F.coeff 1 = 0) (c : ℂ) :
    (X^16*C c*G*F).coeff 18 = c*G.coeff 0*F.coeff 2 := by
  have hd : X^2 ∣ F := X_pow_dvd_iff.mpr (by
    intro n hn
    interval_cases n <;> assumption)
  obtain ⟨H,rfl⟩ := hd
  rw [show X^16*C c*G*(X^2*H) = X^18*(C c*G*H) by ring]
  change (X^18*(C c*G*H)).coeff (0+18) = c*G.coeff 0*(X^2*H).coeff (0+2)
  rw [coeff_X_pow_mul,coeff_X_pow_mul,coeff_mul_zero_actual,coeff_mul_zero_actual,coeff_C_zero]

theorem shape_eval (A B : ℂ) (w : Fin 3 → ℂ) :
    MvPolynomial.eval w (Six.shape A B) =
      internal (w 0) (w 1) (w 2) *
        (A*w 0^2 + B*(w 0*w 1+w 0*w 2-2*w 1*w 2)) := by
  simp only [Six.shape,map_mul,map_sub,map_add,map_pow,MvPolynomial.eval_C,
    MvPolynomial.eval_X,internal,zero_sub,neg_sq,show (w 0-w 1)^2 = (w 1-w 0)^2 by ring,
    show (w 0-w 2)^2 = (w 2-w 0)^2 by ring]
  ring

open MvPolynomial in
theorem Sites.leading {S : JainA02RelativeIdeal.P 5} {A B : ℂ} {T R : RPoly k s}
    (hz : q.joined z) (hR : Eq14GroupedFactor k s = q.inside * R)
    (hS : ∀ w : Fin 3 → ℂ, MvPolynomial.eval w (Six.fuse S) =
      (line z (q.velocity 0 (w 0) (w 1) (w 2)) (Eq14GroupedFactor k s*T)).coeff 18)
    (hT : ∀ v x y, let F := line z (q.velocity 0 v x y) T
      F.coeff 0 = 0 ∧ F.coeff 1 = 0 ∧ F.coeff 2 = A*v^2+B*(v*x+v*y-2*x*y)) :
    Six.fuse S = Six.shape (MvPolynomial.eval z R * A) (MvPolynomial.eval z R * B) := by
  apply MvPolynomial.funext
  intro w
  obtain ⟨h0,h1,h2⟩ := hT (w 0) (w 1) (w 2)
  rw [hS,hR,map_mul,map_mul,Sites.line_inside hz,coeff_lead _ _ h0 h1,
    line_zero,h2,shape_eval]
  ring

end FQHEResearch.SingleHole

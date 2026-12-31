import FQHEResearch.StaticD06Taylor

/-! All holomorphic orders of the polar series, separating the three
possible powers of the conjugate relative variable. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 StaticD05.Four StaticD01 MvPolynomial
noncomputable section

variable (e : Edge) (s : Pattern 4) (F : Wave 4) (u : Sample 4) (a : ℕ)

theorem displaced_taylor :
    let w := Polynomial.C (star (gaussian (ends e).1 u (ends e).1))
    let V := fun f => Polynomial.C (view e u (taylor e a f))
    (displaced e s F u).coeff a =
      V (regular (ends e).1 (ends e).2 F s) +
        w * V (plusBars e s F - common e (twoBars e s F)) +
        (w*w - Polynomial.X*Polynomial.X) * V (twoBars e s F) +
        Polynomial.X * V (anti e s F) := by
  rw [displaced_eq]
  simp only [StaticD01.Plane.c,← map_mul (Polynomial.C : Polynomial ℂ →+* StaticD01.Series ℂ),
    ← map_sub (Polynomial.C : Polynomial ℂ →+* StaticD01.Series ℂ),Polynomial.coeff_add,
    Polynomial.coeff_C_mul,shift_taylor]

theorem packet_hol :
    ((displaced e s F u).coeff a).coeff 0 =
      centerPacket (ends e).1 (Four.chart e (taylor e a (ground e s F)))
        (Four.chart e (taylor e a (plusBars e s F)))
        (Four.chart e (taylor e a (twoBars e s F))) u := by
  rw [displaced_taylor,centerPacket_apply,center_constant]
  simp [taylor_common,view_scale]

theorem packet_bar :
    ((displaced e s F u).coeff a).coeff 1 = view e u (taylor e a (anti e s F)) := by
  rw [displaced_taylor]
  simp [Polynomial.mul_coeff_one]

theorem packet_double :
    ((displaced e s F u).coeff a).coeff 2 = -view e u (taylor e a (twoBars e s F)) := by
  rw [displaced_taylor]
  simp [sub_mul,← pow_two,Polynomial.coeff_X_pow]
  left
  rw [← map_pow,Polynomial.coeff_C,if_neg (by omega)]

theorem packet_high (b : ℕ) :
    ((displaced e s F u).coeff a).coeff (b+3) = 0 := by
  rw [displaced_taylor]
  simp [sub_mul,← pow_two,Polynomial.coeff_X_pow]
  left
  rw [← map_pow,Polynomial.coeff_C,if_neg (by omega)]

end
end FQHEResearch.StaticD06

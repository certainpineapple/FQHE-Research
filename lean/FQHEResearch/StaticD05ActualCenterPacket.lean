import FQHEResearch.StaticD05PairRowSources
import FQHEResearch.StaticD05GaussianExcitationGram

/-! Centre packet pointwise calibration on the same product Gaussian
sample used by D.2. No operator or integral equality is assumed. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD01 MvPolynomial Sector
noncomputable section

variable {s : ℕ}

theorem actual_center_packet_apply {i j : Fin s} (hne : i ≠ j)
    (u : Sample s) (f g h : P s) :
    let w := star (gaussian i u i)
    let V := pairCenterEval i j (gaussian i u)
    guidingCenterPacket i (pairCenterRead i j f) (pairCenterRead i j g)
      (pairCenterRead i j h) u =
      V f - 1/2*V (pairCommon i j g) +
      1/4*V (pairCommon i j (pairCommon i j h)) +
      w*(V g-V (pairCommon i j h)) + w*w*V h := by
  have hr : (pairRoot:ℂ)^2 = 1/2 := by
    rw [← Complex.ofReal_pow,pair_root_sq]; push_cast; rfl
  have hx : Sector.evaluate u (X i) = Four.sample (u i) := eval_X _
  have hc (a : ℂ) : Sector.evaluate u (C a) = a := eval_C _
  have hv (x : P s) : Sector.evaluate u (pairCenterRead i j x) =
      pairCenterEval i j (gaussian i u) x := (pair_center_chart_eval hne u x).symm
  simp only [guidingCenterPacket,guidingExcitation,guidingValue,Pi.add_apply,Pi.smul_apply,
    Pi.mul_apply,Pi.sub_apply,Pi.star_apply,smul_eq_mul,gaussian_pair_center,star_mul',
    show star (pairRoot:ℂ) = pairRoot from Complex.conj_ofReal _,
    pair_center_read_common hne,pderiv_C_mul,map_mul,hc,hx,hv]
  ring_nf
  rw [hr]
  ring

end
end FQHEResearch.StaticD05

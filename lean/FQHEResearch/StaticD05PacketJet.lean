import FQHEResearch.StaticD05Orthogonal
import FQHEResearch.StaticD05JetSeries
import FQHEResearch.StaticD05Oscillator

/-! Identify the pointwise contact jet with a packet of orthogonal
center excitations, before taking any Gaussian integral. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane StaticD01 MvPolynomial
noncomputable section

variable (e : Fin 6) (s : Pattern 4) (F : Wave 4) (u : Sample 4)

theorem centerPacket_apply (f g h : P 4) :
    let w := star (gaussian (ends e).1 u (ends e).1)
    centerPacket (ends e).1 (chart e f) (chart e g) (chart e h) u =
      view e u f - 1/2 * view e u (common e g) +
      1/4 * view e u (common e (common e h)) +
      w * (view e u g - view e u (common e h)) + w*w * view e u h := by
  have hr : (halfRoot : ℂ)^2 = 1/2 := by
    rw [← Complex.ofReal_pow,halfRoot_sq]; push_cast; rfl
  have hx : atSample u (X (ends e).1) = sample (u (ends e).1) := eval_X _
  have hc (a : ℂ) : atSample u (C a) = a := eval_C _
  simp only [centerPacket,excitation,value,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,Pi.sub_apply,
    Pi.star_apply,smul_eq_mul,gaussian_center,star_mul',
    show star (halfRoot : ℂ) = halfRoot from Complex.conj_ofReal _,view,RingHom.comp_apply,
    chart_common,pderiv_C_mul,map_mul,hc,hx]
  ring_nf
  rw [hr]
  ring

def source (p : ℕ) (e : Fin 6) (s : Pattern 4) (F : Wave 4) : Fin 4 → P 4 :=
  ![derive p e (ground e s F),derive p e (plusBars e s F),derive p e (twoBars e s F),
    anti e s F]

theorem center_source (p : ℕ) (a : Fin 4) :
    center e (source p e s F a) = row p e s a F := by
  fin_cases a <;> by_cases h : p = 1 <;>
    simp only [source,row,hol,derive,h,if_true,if_false] <;> rfl

theorem hol_packet {p : ℕ} (hp : p = 1 ∨ p = 2) :
    ((displaced e s F u).coeff (p-1)).coeff 0 =
      centerPacket (ends e).1 (chart e (source p e s F 0))
        (chart e (source p e s F 1)) (chart e (source p e s F 2)) u := by
  rw [displaced_hol e s F u hp,centerPacket_apply,center_constant]
  simp only [map_add,map_sub,map_smul,derive_common,view_scale]
  rfl

end
end FQHEResearch.StaticD05.Four

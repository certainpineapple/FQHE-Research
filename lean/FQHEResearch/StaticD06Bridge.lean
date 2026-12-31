import FQHEResearch.StaticD06Integral
import FQHEResearch.StaticD06Scale
import FQHEResearch.StaticD06Theorem
import FQHEResearch.StaticD05Subsets

/-! Equality of D.14 on the original polar-integral unit sphere
and in oscillator coordinates. -/

namespace FQHEResearch.StaticD06
open StaticD03 StaticD03.Plane StaticD05 StaticD05.Four MvPolynomial
noncomputable section

variable {M p : ℕ} {x : P 4}

theorem integral_four_eq (hp : 3 ≤ p) (hm : p ≤ M) (x : P 4) :
    connectedFour p M x = planarFour p M x := by
  have ha : joined p M x = minimum (fun F => ∑ e, planarContact p M e F) (Lifts M x) :=
    minimum_congr fun _ h => Finset.sum_congr rfl fun e _ => contact_integral hp hm h e
  have hb (t : Fin 7) : cluster p M t x =
      minimum (fun F => ∑ e, if Inside t e then planarContact p M e F else 0) (Lifts M x) := by
    apply minimum_congr
    intro F hf
    unfold within
    exact Finset.sum_congr rfl fun e _ => by rw [contact_integral hp hm hf e]
  have hc (e : Edge) : onePair (ends e).1 (ends e).2 p M x =
      minimum (planarContact p M e) (Lifts M x) :=
    minimum_congr fun _ hf => contact_integral hp hm hf e
  simp only [connectedFour,ha,hb,hc,planarFour]

theorem gaussian_mass (hx : Relative 4 M x) (hM : 0 < M) : gaussianSize x = fockMass M x := by
  rw [size_eq hx hM,Four.size,Nat.sub_add_cancel hM]
  rfl

theorem physical_smul (hs : Physical p x) (z : ℂ) : Physical p (z • x) := by
  intro i j hij
  rw [← C_mul',map_mul,rename_C,hs i j hij,mul_left_comm]

theorem normalize_input (hp : 3 ≤ p) (hm : p ≤ M) (hx : Relative 4 M x)
    (hs : Physical p x) (hn : 0 < fockMass M x) :
    planarFour p M x / fockMass M x ∈ connectedFour p M '' unitBlock p M := by
  let z := ((Real.sqrt (fockMass M x) : ℂ))⁻¹
  have hz : z ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn).ne')
  have hw : ‖z‖^2 = (fockMass M x)⁻¹ := by
    unfold z
    rw [norm_inv,inv_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt hn.le]
  have hr : Relative 4 M (z • x) := by rw [← C_mul']; exact hx.scale _
  refine ⟨z • x,⟨hr,physical_smul hs z,?_⟩,?_⟩
  · rw [gaussian_mass hr (by omega),mass_scale,hw,inv_mul_cancel₀ hn.ne']
  · rw [integral_four_eq hp hm,planar_four_eq hp,osc_scale hx hz,hw,inv_mul_eq_div]

theorem integral_values (hp : 3 ≤ p) (hm : p ≤ M) :
    connectedFour p M '' unitBlock p M = planarValues p M := by
  ext r
  constructor
  · rintro ⟨f,⟨hf,hs,hu⟩,rfl⟩
    rw [gaussian_mass hf (by omega)] at hu
    exact ⟨f,hf,hs,by rw [hu]; norm_num,by rw [integral_four_eq hp hm,hu,div_one]⟩
  · rintro ⟨f,hf,hs,hn,rfl⟩
    exact normalize_input hp hm hf hs hn

theorem integral_width (hp : 3 ≤ p) (hm : p ≤ M) :
    integralWidth p M = width (planarValues p M) := by
  rw [integralWidth,diameter,integral_values hp hm]
  rfl

theorem sector_width (hp : 3 ≤ p) (hm : p ≤ M) :
    Sector.width 4 p M = width (planarValues p M) := by
  rw [← integral_width hp hm,Sector.width,funext (Sector.four p M)]
  rfl

end
end FQHEResearch.StaticD06

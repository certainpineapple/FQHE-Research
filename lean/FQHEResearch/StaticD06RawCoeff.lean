import FQHEResearch.StaticD06Extract

/-! Unnormalized coefficients allow the spectator metric to factor
without square roots. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 StaticD05.Four MvPolynomial
noncomputable section

def rawCoeff (e : Edge) (n j k : ℕ) (g : P 4) :=
  pairing (k+n+j) (directed e n j k) g / (ketWeight n j k : ℂ)

theorem weight_order (e : Edge) (n j k : ℕ) :
    ketWeight n (order e j k).1 (order e j k).2 = ketWeight n j k := by
  unfold order
  split
  · rfl
  · have hs (m : ℕ) : oscillatorWeight 2 m = oscillatorWeight 1 m := rfl
    simp only [ketWeight,hs,mul_right_comm]

theorem weight_split (n j k : ℕ) :
    ketWeight n j k = oscillatorWeight 1 j * ketWeight n 0 k := by
  rw [ketWeight,ketWeight,show oscillatorWeight 1 0 = 1 from rfl]
  ring

theorem rawCoeff_extract (e : Edge) (n j k : ℕ) (g : P 4) :
    rawCoeff e n 0 k (extract e j g) = rawCoeff e n j k g := by
  rw [rawCoeff,rawCoeff,Nat.add_zero,extract_pairing]
  rw [weight_split n j k,Nat.cast_mul]
  ring

theorem rawCoeff_mul (e : Edge) (n j k : ℕ) (z : ℂ) (g : P 4) :
    rawCoeff e n j k (C z * g) = z * rawCoeff e n j k g := by
  rw [rawCoeff,pairing_mul,mul_div_assoc,rawCoeff]

theorem rawCoeff_add (e : Edge) (n j k : ℕ) (f g : P 4) :
    rawCoeff e n j k (f+g) = rawCoeff e n j k f + rawCoeff e n j k g := by
  rw [rawCoeff,pairing_add,add_div]
  rfl

theorem rawCoeff_norm (e : Edge) (n j k : ℕ) (g : P 4) :
    coefficient (k+n+j) (chart e) g (order e j k) =
      (root (k+n+j) (chart e,order e j k) : ℂ) * rawCoeff e n j k g := by
  have hn : count (k+n+j) (chart e,order e j k) = n := by
    simp only [count,order_add]
    omega
  have hw : (root (k+n+j) (chart e,order e j k) : ℂ)^2 = ketWeight n j k := by
    rw [root_square,rawWeight,hn,weight_order]
  have hr := Complex.ofReal_ne_zero.mpr (root_pos (k+n+j) (chart e,order e j k)).ne'
  rw [coefficient,basis,pairing_left,star_inv₀,Complex.star_def,Complex.conj_ofReal,raw,hn,
    rawCoeff,directed,← hw]
  field_simp
  ring

theorem rawCoeff_sq (e : Edge) (n j k : ℕ) (g : P 4) :
    ‖coefficient (k+n+j) (chart e) g (order e j k)‖^2 =
      (ketWeight n j k : ℝ) * ‖rawCoeff e n j k g‖^2 := by
  have hn : count (k+n+j) (chart e,order e j k) = n := by
    simp only [count,order_add]
    omega
  rw [rawCoeff_norm,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,root,
    Real.sq_sqrt (by positivity),rawWeight,hn,weight_order]

end
end FQHEResearch.StaticD06

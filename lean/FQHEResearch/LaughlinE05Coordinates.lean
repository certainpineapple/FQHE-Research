import FQHEResearch.LaughlinE05Erase
import FQHEResearch.LaughlinE05Euler

namespace FQHEResearch.LaughlinE05
open PowerSeries Finset
open FQHEResearch.LaughlinE04 (Capped back forward forward_back)
noncomputable section

variable {K : Type} [Field K]

def elem (K : Type) [Field K] (a i : ℕ) : Coord K :=
  if i = 0 then 1 else if i ≤ a then MvPolynomial.X i else 0

def seriesE (K : Type) [Field K] (a : ℕ) : PowerSeries (Coord K) := mk (elem K a)
def seriesH (K : Type) [Field K] (a : ℕ) : PowerSeries (Coord K) :=
  invOfUnit (seriesE K a) 1

def gen (K : Type) [Field K] (a r k : ℕ) : Coord K :=
  coeff _ k (seriesH K a ^ r)

@[simp] theorem coeff_seriesE (a i : ℕ) : coeff (Coord K) i (seriesE K a) = elem K a i :=
  coeff_mk _ _

theorem seriesE_capped (K : Type) [Field K] (a : ℕ) : Capped (seriesE K a) a := by
  intro i hi
  simp [elem, not_le.mpr hi, show i ≠ 0 by omega]

@[simp] theorem elem_zero (K : Type) [Field K] (a : ℕ) : elem K a 0 = 1 := by simp [elem]

@[simp] theorem inverse_series (K : Type) [Field K] (a : ℕ) : seriesE K a * seriesH K a = 1 := by
  apply mul_invOfUnit
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_seriesE,elem_zero]
  rfl

@[simp] theorem seriesH_zero (K : Type) [Field K] (a : ℕ) : coeff _ 0 (seriesH K a) = 1 := by
  have h := congrArg (constantCoeff (Coord K)) (inverse_series K a)
  simpa only [map_mul,map_one,← coeff_zero_eq_constantCoeff_apply,coeff_seriesE,
    elem_zero,one_mul] using h

@[simp] theorem gen_zero (K : Type) [Field K] (a r : ℕ) : gen K a r 0 = 1 := by
  rw [gen,coeff_zero_eq_constantCoeff_apply,map_pow,← coeff_zero_eq_constantCoeff_apply,
    seriesH_zero,one_pow]

theorem map_inverse_series {R : Type} [CommRing R] (f : Coord K →+* R)
    (a : ℕ) {H : PowerSeries R} (he : map f (seriesE K a) * H = 1) :
    map f (seriesH K a) = H := by
  have hh : map f (seriesE K a) * map f (seriesH K a) = 1 := by
    rw [← map_mul,inverse_series,map_one]
  calc
    _ = map f (seriesH K a) * (map f (seriesE K a) * H) := by rw [he,mul_one]
    _ = H := by rw [← mul_assoc,mul_comm _ (map f (seriesE K a)),hh,one_mul]

theorem erase_gen (K : Type) [Field K] (a r k : ℕ) :
    eraseVar (a+1) (gen K (a+1) r k) = gen K a r k := by
  let f : Coord K →+* Coord K := (eraseVar (a+1)).toRingHom
  have he : map f (seriesE K (a+1)) = seriesE K a := by
    ext1 i
    rw [coeff_map,coeff_seriesE,coeff_seriesE]
    change eraseVar (a+1) (elem K (a+1) i) = _
    unfold elem
    split
    · exact map_one _
    split
    · rw [eraseVar_X]
      split
      · rw [if_neg (by omega)]
      · rw [if_pos (by omega)]
    · rw [map_zero,if_neg (by omega)]
  change f _ = _
  rw [gen,← coeff_map,map_pow,map_inverse_series f (a+1)
    (H := seriesH K a) (by rw [he,inverse_series]),gen]

theorem gen_one_var_ne [CharZero K] {r : ℕ} (hr : 0 < r) (k : ℕ) : gen K 1 r k ≠ 0 := by
  let x := -(MvPolynomial.X 1 : Coord K)
  have hE : seriesE K 1 = forward x := by
    ext j
    cases j with
    | zero => simp [forward]
    | succ j =>
      rw [coeff_seriesE,forward,map_sub,coeff_succ_X_mul]
      cases j <;> simp [elem,x]
  have hH : seriesH K 1 = back x := by
    have he := inverse_series K 1
    rw [hE] at he
    calc
      _ = seriesH K 1 * (forward x * back x) := by rw [forward_back,mul_one]
      _ = back x := by rw [← mul_assoc,mul_comm _ (forward x),he,one_mul]
  cases r with
  | zero => omega
  | succ m =>
    rw [gen,hH,coeff_back_pow]
    apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (MvPolynomial.X_ne_zero _)))
    rw [← map_natCast (MvPolynomial.C (σ := ℕ) (R := K)), MvPolynomial.C_ne_zero]
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right _ _)).ne'

end
end FQHEResearch.LaughlinE05
